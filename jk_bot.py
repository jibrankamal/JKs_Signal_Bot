import os, sys, time, json, math, threading, urllib.request, urllib.parse, urllib.error, hashlib, hmac
from datetime import datetime, timezone
from http.server import HTTPServer, BaseHTTPRequestHandler
from concurrent.futures import ThreadPoolExecutor, as_completed

# ============================================================
# JK Signal Engine v1 (Final by Claude) — Standalone Python Bot
# ============================================================
# What it does:
#   Fetches historical candles from MEXC Futures (or WEEX / Bybit), runs the
#   exact Pine logic (Elite, Sniper, Momentum + runners/slots), and sends
#   Telegram + ntfy alerts when a new signal forms on a CLOSED candle.
#
# Modes:
#   python jk_bot.py                    -> normal continuous bot (with health server)
#   python jk_bot.py --once             -> single scan pass (good for cron / GitHub Actions)
#   python jk_bot.py --study            -> research: replay the last days at 5-minute steps (live candle behaviour)
#   python jk_bot.py --backtest         -> research: 2-Layer - Pine Mode + Bot Mode + X
#   python jk_bot.py --check BTC 1h     -> inspect latest signal state for a symbol & tf
#   python jk_bot.py --list-symbols     -> print available perpetual symbols
#   python jk_bot.py --get-chat-id      -> print recent Telegram chat_ids for your bot
#   python jk_bot.py --test-telegram    -> send a test message and exit
# ============================================================

# ---------------- USER SETTINGS (can also be set via ENV) ----------------
TELEGRAM_TOKEN = os.environ.get("TELEGRAM_TOKEN", "").strip()
TELEGRAM_CHAT_ID = os.environ.get("CHAT_ID", os.environ.get("TELEGRAM_CHAT_ID", "")).strip()
NTFY_TOPIC = os.environ.get("NTFY_TOPIC", "").strip()
NTFY_SERVER = os.environ.get("NTFY_SERVER", "https://ntfy.sh").strip().rstrip("/")

DATA_SOURCE = os.environ.get("DATA_SOURCE", "mexc").strip().lower()  # mexc | weex | bybit
FALLBACK_SOURCE = os.environ.get("FALLBACK_SOURCE", "weex").strip().lower()  # fallback if primary fails
TIMEFRAMES = [x.strip().lower() for x in os.environ.get("TIMEFRAMES", "1h,2h,4h,1d,1w").split(",") if x.strip()]
TOP_N_COINS = int(os.environ.get("TOP_N_COINS", "0"))  # 0 = all USDT perpetuals; e.g. 50 = top 50 by 24h volume
SYMBOLS_ENV = os.environ.get("SYMBOLS", "").strip()  # optional comma-separated list, e.g. "BTC,ETH,SOL,SUI"

POLL_SECONDS = int(os.environ.get("POLL_SECONDS", "300"))  # how often the loop checks (seconds)
MAX_WORKERS = int(os.environ.get("MAX_WORKERS", "8"))
CANDLE_LIMIT = int(os.environ.get("CANDLE_LIMIT", "350"))  # >= WARM_BARS + 60
STATE_FILE = os.environ.get("STATE_FILE", "jk_state.json")
PORT = int(os.environ.get("PORT", "8080"))
SCAN_SUMMARY = os.environ.get("SCAN_SUMMARY", "0") == "1"  # optional "scan done" message after a run
FORCE_RESCAN = os.environ.get("FORCE_RESCAN", "0") == "1"  # 1 = ignore already-seen candle & re-alert last bar
ONCE_WINDOW_SEC = int(os.environ.get("ONCE_WINDOW", "7200"))  # in --once mode, alert candles closed within last N sec (default 2h)
MAX_SIGNAL_AGE_BARS = int(os.environ.get("MAX_SIGNAL_AGE_BARS", "1"))  # 0 = only signal formed on exact latest closed bar; 1 = also if formed 1 bar ago

# Alert filters (match Pine alerts)
ALERT_ELITE = os.environ.get("ALERT_ELITE", "1") == "1"
ALERT_SNIPER = os.environ.get("ALERT_SNIPER", "1") == "1"
ALERT_MOMENTUM = os.environ.get("ALERT_MOMENTUM", "1") == "1"
ALERT_SLOT_C = os.environ.get("ALERT_SLOT_C", "0") == "1"  # Pine default: false
SKIP_STALE = os.environ.get("SKIP_STALE", "1") == "1"  # skip if TP1/TP2 already hit or signal expired
BLOCK_OPPOSITE_SAME_TF = os.environ.get("BLOCK_OPPOSITE_SAME_TF", "1") == "1"  # skip if both LONG & SHORT fire on same symbol+TF
MIN_RR_TO_TP1 = float(os.environ.get("MIN_RR_TO_TP1", "0.0"))  # e.g. 0.5 to require at least 0.5R to TP1

# ---------------- EXACT PINE ENGINE PARAMETERS ----------------
ATR_LEN = 14
RISK_PCT = 0.015
TP1_MULT = 1.0
TP2_MULT = 1.98
TP3_MULT = 2.95

ELITE_FAST = 5
ELITE_SLOW = 13
ELITE_SWING = 5
ELITE_ATR_MIN = 0.008
ELITE_ATR_MAX = 0.055
ELITE_VOL_MIN = 0.85

SNIPER_RSI_LEN = 7
SNIPER_RSI_OS = 32.0
SNIPER_RSI_OB = 68.0
SNIPER_BB_LEN = 14
SNIPER_BB_MULT = 1.8
SNIPER_VOL_MIN = 0.90

MOM_EMA_FAST = 8
MOM_EMA_MID = 21
MOM_EMA_SLOW = 55
MOM_ADX_LEN = 14
MOM_ADX_MIN = 20.0
MOM_VOL_MIN = 1.0

RUNNERS_BASE = [
    (0, None),
    (1, 0.003),
    (2, 0.005),
    (3, 0.008),
]
RUNNERS_1H = [
    (0, None),
    (1, 0.002),
    (2, 0.0035),
    (3, 0.006),
]

ENGINE_ON = [True, True, True]
USE_INV = [True, False, False]
USE_GATE = [True, False, False]
USE_SLOT_D = False
MAX_TRADES = 6
WARM_BARS = 80

ENG_NAMES = ["Elite", "Sniper", "Momentum"]
ENG_ALERT = [ALERT_ELITE, ALERT_SNIPER, ALERT_MOMENTUM]

TF_MIN = {
    "1m": 1, "3m": 3, "5m": 5, "15m": 15, "30m": 30,
    "1h": 60, "2h": 120, "4h": 240, "6h": 360, "12h": 720,
    "1d": 1440, "1w": 10080,
}

# ============================================================
# MATH & INDICATOR HELPERS (exact Pine / TradingView equivalents)
# ============================================================
NAN = float("nan")


def is_na(x):
    return x is None or (isinstance(x, float) and math.isnan(x))


def nz(x, rep=0.0):
    return rep if is_na(x) else x


def na_series(n):
    return [NAN] * n


def shift_series(arr, k):
    n = len(arr)
    out = na_series(n)
    if k == 0:
        return list(arr)
    if k > 0:
        for i in range(k, n):
            out[i] = arr[i - k]
    else:
        sk = -k
        for i in range(0, n - sk):
            out[i] = arr[i + sk]
    return out


def sma(src, length):
    n = len(src)
    out = na_series(n)
    if length <= 0:
        return out
    csum = 0.0
    valid = 0
    for i in range(n):
        v = src[i]
        if not is_na(v):
            csum += v
            valid += 1
        if i >= length:
            old = src[i - length]
            if not is_na(old):
                csum -= old
                valid -= 1
        if i >= length - 1 and valid == length:
            out[i] = csum / length
    return out


def ema(src, length):
    # Pine ta.ema: starts with SMA of first `length` valid values, then alpha = 2 / (length + 1)
    n = len(src)
    out = na_series(n)
    if length <= 0 or n == 0:
        return out
    alpha = 2.0 / (length + 1.0)
    buf = []
    prev = NAN
    for i in range(n):
        v = src[i]
        if is_na(v):
            out[i] = prev
            continue
        if is_na(prev):
            buf.append(v)
            if len(buf) == length:
                prev = sum(buf) / length
                out[i] = prev
        else:
            prev = alpha * v + (1.0 - alpha) * prev
            out[i] = prev
    return out


def rma(src, length):
    # Pine ta.rma: starts with SMA of first `length` valid values, then alpha = 1 / length
    n = len(src)
    out = na_series(n)
    if length <= 0 or n == 0:
        return out
    alpha = 1.0 / length
    buf = []
    prev = NAN
    for i in range(n):
        v = src[i]
        if is_na(v):
            out[i] = prev
            continue
        if is_na(prev):
            buf.append(v)
            if len(buf) == length:
                prev = sum(buf) / length
                out[i] = prev
        else:
            prev = alpha * v + (1.0 - alpha) * prev
            out[i] = prev
    return out


def tr_series(h, l, c):
    n = len(c)
    out = na_series(n)
    for i in range(n):
        if is_na(h[i]) or is_na(l[i]):
            continue
        if i == 0 or is_na(c[i - 1]):
            out[i] = h[i] - l[i]
        else:
            out[i] = max(h[i] - l[i], abs(h[i] - c[i - 1]), abs(l[i] - c[i - 1]))
    return out


def atr_rma(h, l, c, length):
    return rma(tr_series(h, l, c), length)


def stdev(src, length):
    # Pine ta.stdev uses population stdev (ddof=0)
    n = len(src)
    out = na_series(n)
    if length <= 0:
        return out
    for i in range(length - 1, n):
        win = src[i - length + 1:i + 1]
        if any(is_na(x) for x in win):
            continue
        mean = sum(win) / length
        var = sum((x - mean) ** 2 for x in win) / length
        out[i] = math.sqrt(var)
    return out


def rsi_tv(src, length):
    n = len(src)
    out = na_series(n)
    if n == 0 or length <= 0:
        return out
    gains = na_series(n)
    losses = na_series(n)
    for i in range(1, n):
        if is_na(src[i]) or is_na(src[i - 1]):
            continue
        d = src[i] - src[i - 1]
        gains[i] = max(d, 0.0)
        losses[i] = max(-d, 0.0)
    ag = rma(gains[1:], length)
    al = rma(losses[1:], length)
    for i in range(1, n):
        g = ag[i - 1]
        lo = al[i - 1]
        if is_na(g) or is_na(lo):
            continue
        if lo == 0.0:
            out[i] = 100.0
        elif g == 0.0:
            out[i] = 0.0
        else:
            out[i] = 100.0 - (100.0 / (1.0 + g / lo))
    return out


def highest(src, length):
    n = len(src)
    out = na_series(n)
    if length <= 0:
        return out
    for i in range(length - 1, n):
        win = src[i - length + 1:i + 1]
        if any(is_na(x) for x in win):
            continue
        out[i] = max(win)
    return out


def lowest(src, length):
    n = len(src)
    out = na_series(n)
    if length <= 0:
        return out
    for i in range(length - 1, n):
        win = src[i - length + 1:i + 1]
        if any(is_na(x) for x in win):
            continue
        out[i] = min(win)
    return out


def crossover(a, b):
    n = len(a)
    out = [False] * n
    for i in range(1, n):
        if not (is_na(a[i]) or is_na(b[i]) or is_na(a[i - 1]) or is_na(b[i - 1])):
            out[i] = (a[i] > b[i]) and (a[i - 1] <= b[i - 1])
    return out


def crossunder(a, b):
    n = len(a)
    out = [False] * n
    for i in range(1, n):
        if not (is_na(a[i]) or is_na(b[i]) or is_na(a[i - 1]) or is_na(b[i - 1])):
            out[i] = (a[i] < b[i]) and (a[i - 1] >= b[i - 1])
    return out


def adx_tv(h, l, c, length):
    n = len(c)
    out = na_series(n)
    if n < 2 or length <= 0:
        return out
    up = na_series(n)
    dn = na_series(n)
    for i in range(1, n):
        if is_na(h[i]) or is_na(h[i - 1]) or is_na(l[i]) or is_na(l[i - 1]):
            continue
        u = h[i] - h[i - 1]
        d = l[i - 1] - l[i]
        up[i] = u if (u > d and u > 0.0) else 0.0
        dn[i] = d if (d > u and d > 0.0) else 0.0
    atr_s = atr_rma(h, l, c, length)
    rup = rma(up[1:], length)
    rdn = rma(dn[1:], length)
    dx = na_series(n)
    for i in range(1, n):
        a = atr_s[i]
        u = rup[i - 1]
        d = rdn[i - 1]
        if is_na(a) or is_na(u) or is_na(d) or a == 0.0:
            continue
        pdi = 100.0 * u / a
        mdi = 100.0 * d / a
        s = pdi + mdi
        if s > 0.0:
            dx[i] = 100.0 * abs(pdi - mdi) / s
    adx_s = rma(dx[1:], length)
    for i in range(1, n):
        out[i] = adx_s[i - 1]
    return out


# ============================================================
# HTF ALIGNMENT (f_htf / request.security equivalent)
# ============================================================
def tf_to_htf_minutes(tfmin):
    if tfmin <= 5:
        return 60
    if tfmin <= 15:
        return 240
    if tfmin <= 60:
        return 240
    if tfmin <= 240:
        return 1440
    return 10080


def build_htf_full(htf_rows):
    # htf_rows: list of [open_time_ms, o, h, l, c, v] sorted ascending
    if not htf_rows:
        return None
    t = [int(r[0]) for r in htf_rows]
    o = [float(r[1]) for r in htf_rows]
    h = [float(r[2]) for r in htf_rows]
    l = [float(r[3]) for r in htf_rows]
    c = [float(r[4]) for r in htf_rows]
    v = [float(r[5]) for r in htf_rows]
    ema21 = ema(c, 21)
    ema55 = ema(c, 55)
    vol_sma = sma(v, 20)
    bull = [False] * len(c)
    bear = [False] * len(c)
    for i in range(len(c)):
        if not (is_na(c[i]) or is_na(ema21[i]) or is_na(ema55[i])):
            bull[i] = (c[i] > ema21[i]) and (ema21[i] > ema55[i])
            bear[i] = (c[i] < ema21[i]) and (ema21[i] < ema55[i])
    return {"t": t, "v": v, "vol_sma": vol_sma, "bull": bull, "bear": bear}


def align_htf(ltf_t_ms, tf_ms, htf):
    # Matches Pine request.security(..., barmerge.lookahead_off):
    # A HTF bar starting at ht_open finishes at ht_open + htf_ms; it is only
    # completely closed/confirmed once ltf_bar_close >= ht_open + htf_ms.
    n = len(ltf_t_ms)
    hE = [0.0] * n
    hV = [0.0] * n
    hA = [1.0] * n
    hB = [False] * n
    hBr = [False] * n
    if not htf or not htf["t"]:
        return hE, hV, hA, hB, hBr
    ht = htf["t"]
    m = len(ht)
    # infer htf step
    if m >= 2:
        step = min(ht[k] - ht[k - 1] for k in range(1, min(m, 20)) if ht[k] > ht[k - 1])
    else:
        step = 86400000
    idx = 0
    for i in range(n):
        ltf_close = int(ltf_t_ms[i]) + tf_ms
        while idx + 1 < m and (ht[idx + 1] + step) <= ltf_close:
            idx += 1
        if (ht[idx] + step) <= ltf_close:
            hE[i] = 1.0 if htf["bull"][idx] else (-1.0 if htf["bear"][idx] else 0.0)
            vv = htf["v"][idx]
            aa = htf["vol_sma"][idx]
            hV[i] = 0.0 if is_na(vv) else vv
            hA[i] = 1.0 if (is_na(aa) or aa <= 0.0) else aa
            hB[i] = bool(htf["bull"][idx])
            hBr[i] = bool(htf["bear"][idx])
    return hE, hV, hA, hB, hBr


# ============================================================
# CORE PINE ENGINE & PORTFOLIO / RUNNER SIMULATOR
# ============================================================
def atr_params(tfmin):
    if tfmin <= 5:
        return 1.3, 0.004, 0.025
    if tfmin <= 15:
        return 1.5, 0.006, 0.035
    if tfmin <= 60:
        return 1.8, 0.008, 0.050
    if tfmin <= 240:
        return 2.0, 0.010, 0.065
    return 2.2, 0.012, 0.080


def runners_for(tf):
    return RUNNERS_1H if tf == "1h" else RUNNERS_BASE


def compute_engines(D, tfmin):
    c, h, l, v = D["c"], D["h"], D["l"], D["v"]
    n = len(c)
    hE = D.get("hEma", [0.0] * n)
    hV = D.get("hVol", [0.0] * n)
    hA = D.get("hAvg", [1.0] * n)
    hB = D.get("hBull", [False] * n)
    hBr = D.get("hBear", [False] * n)

    atr = atr_rma(h, l, c, ATR_LEN)
    volAvg = sma(v, 20)
    volRatio = [1.0 if (is_na(volAvg[i]) or volAvg[i] <= 0.0 or is_na(v[i])) else v[i] / volAvg[i] for i in range(n)]

    # --- Engine 0: Elite ---
    eFast = ema(c, ELITE_FAST)
    eSlow = ema(c, ELITE_SLOW)
    eBullC = crossover(eFast, eSlow)
    eBearC = crossunder(eFast, eSlow)
    eHigh = highest(h, ELITE_SWING)
    eLow = lowest(l, ELITE_SWING)
    eHigh1 = shift_series(eHigh, 1)
    eLow1 = shift_series(eLow, 1)

    # --- Engine 1: Sniper ---
    sRsi = rsi_tv(c, SNIPER_RSI_LEN)
    sRsi1 = shift_series(sRsi, 1)
    sBasis = sma(c, SNIPER_BB_LEN)
    sDev = stdev(c, SNIPER_BB_LEN)
    sUpper = [NAN if (is_na(sBasis[i]) or is_na(sDev[i])) else sBasis[i] + SNIPER_BB_MULT * sDev[i] for i in range(n)]
    sLower = [NAN if (is_na(sBasis[i]) or is_na(sDev[i])) else sBasis[i] - SNIPER_BB_MULT * sDev[i] for i in range(n)]

    # --- Engine 2: Momentum ---
    mFast = ema(c, MOM_EMA_FAST)
    mMid = ema(c, MOM_EMA_MID)
    mSlow = ema(c, MOM_EMA_SLOW)
    mAdx = adx_tv(h, l, c, MOM_ADX_LEN)

    eL = [False] * n
    eS = [False] * n
    sL = [False] * n
    sS = [False] * n
    mL = [False] * n
    mS = [False] * n

    for i in range(n):
        if is_na(c[i]) or c[i] <= 0.0:
            continue
        a = atr[i]
        atrPct = 0.0 if is_na(a) else a / c[i]
        htfRatio = 1.0 if (hA[i] <= 0.0) else (hV[i] / hA[i])
        htfOk = (htfRatio > 0.7) or (hV[i] == 0.0)
        volOk = (volRatio[i] >= ELITE_VOL_MIN) and htfOk
        atrOk = (atrPct >= ELITE_ATR_MIN) and (atrPct <= ELITE_ATR_MAX)

        if not is_na(eFast[i]) and not is_na(eSlow[i]):
            if eBullC[i] and not is_na(eHigh1[i]) and c[i] > eHigh1[i] and eFast[i] > eSlow[i] and hE[i] >= 0.0 and volOk and atrOk:
                eL[i] = True
            if eBearC[i] and not is_na(eLow1[i]) and c[i] < eLow1[i] and eFast[i] < eSlow[i] and hE[i] <= 0.0 and volOk and atrOk:
                eS[i] = True

        if not is_na(sRsi[i]) and not is_na(sRsi1[i]) and not is_na(sLower[i]) and not is_na(sUpper[i]):
            if sRsi[i] < SNIPER_RSI_OS and sRsi[i] > sRsi1[i] and c[i] <= sLower[i] and volRatio[i] >= SNIPER_VOL_MIN and not hB[i]:
                sL[i] = True
            if sRsi[i] > SNIPER_RSI_OB and sRsi[i] < sRsi1[i] and c[i] >= sUpper[i] and volRatio[i] >= SNIPER_VOL_MIN and not hBr[i]:
                sS[i] = True

        if not is_na(mFast[i]) and not is_na(mMid[i]) and not is_na(mSlow[i]) and not is_na(mAdx[i]):
            bullStack = (mFast[i] > mMid[i]) and (mMid[i] > mSlow[i])
            bearStack = (mFast[i] < mMid[i]) and (mMid[i] < mSlow[i])
            if bullStack and mAdx[i] >= MOM_ADX_MIN and volRatio[i] >= MOM_VOL_MIN and c[i] > mFast[i] and hE[i] >= 0.0:
                mL[i] = True
            if bearStack and mAdx[i] >= MOM_ADX_MIN and volRatio[i] >= MOM_VOL_MIN and c[i] < mFast[i] and hE[i] <= 0.0:
                mS[i] = True

    engL = [eL, sL, mL]
    engS = [eS, sS, mS]
    invBull = [eS, mS, sS]
    invBear = [eL, mL, sL]
    fBull = [eS, sS, mS]
    fBear = [eL, sL, mL]
    return engL, engS, invBull, invBear, fBull, fBear


class Trd:
    __slots__ = ("act", "ep", "sl", "t1", "t2", "t3", "hit1", "hit2", "bi")

    def __init__(self):
        self.act = False
        self.ep = 0.0
        self.sl = 0.0
        self.t1 = 0.0
        self.t2 = 0.0
        self.t3 = 0.0
        self.hit1 = False
        self.hit2 = False
        self.bi = -1


def open_trade(tr, is_short, ep, atr_v, idx, mult, mn, mx, fixed):
    tr.act = True
    tr.ep = ep
    tr.bi = idx
    tr.hit1 = False
    tr.hit2 = False
    if fixed is not None:
        r = ep * fixed
    else:
        raw = 0.0 if is_na(atr_v) else atr_v * mult
        r = max(ep * mn, min(ep * mx, raw))
    if not is_short:
        tr.sl = ep - r
        tr.t1 = ep + r * TP1_MULT
        tr.t2 = ep + r * TP2_MULT
        tr.t3 = ep + r * TP3_MULT
    else:
        tr.sl = ep + r
        tr.t1 = ep - r * TP1_MULT
        tr.t2 = ep - r * TP2_MULT
        tr.t3 = ep - r * TP3_MULT


def track(tr, is_short, hi, lo):
    if not tr.act or is_na(hi) or is_na(lo):
        return
    if not is_short:
        if not tr.hit1 and hi >= tr.t1:
            tr.hit1 = True
            tr.sl = max(tr.sl, tr.ep)
        if tr.hit1 and not tr.hit2 and hi >= tr.t2:
            tr.hit2 = True
            tr.sl = max(tr.sl, tr.t1)
        if lo <= tr.sl:
            tr.act = False
    else:
        if not tr.hit1 and lo <= tr.t1:
            tr.hit1 = True
            tr.sl = min(tr.sl, tr.ep)
        if tr.hit1 and not tr.hit2 and lo <= tr.t2:
            tr.hit2 = True
            tr.sl = min(tr.sl, tr.t1)
        if hi >= tr.sl:
            tr.act = False


def simulate(D, tfmin, tf=None, max_events=None):
    # Returns list of event tuples:
    # (bar_idx, eng_idx, runner_id, side_str, ep, sl, tp1, tp2, tp3, stale_bool, active_bool)
    n = len(D["c"])
    engL, engS, invBull, invBear, fBull, fBear = compute_engines(D, tfmin)
    atr = atr_rma(D["h"], D["l"], D["c"], ATR_LEN)
    mult, mn, mx = atr_params(tfmin)
    c, h, l = D["c"], D["h"], D["l"]
    runners = runners_for(tf)
    trades = {(e, r, s): Trd() for e in range(3) for r, _ in runners for s in (0, 1)}
    events = []

    for i in range(WARM_BARS, n):
        ep0, atr0 = c[i - 1], atr[i - 1]
        for e in range(3):
            if not ENGINE_ON[e]:
                continue
            for r, fixed in runners:
                if fixed is None and is_na(atr0):
                    continue
                A, B = trades[(e, r, 0)], trades[(e, r, 1)]
                if r == 4:
                    pA, pB = trades[(e, 0, 0)], trades[(e, 0, 1)]
                    lT = engL[e][i] and not (pA.act and pA.bi == i)
                    sT = engS[e][i] and not (pB.act and pB.bi == i)
                    iBull, iBear = fBull[e][i], fBear[e][i]
                else:
                    lT, sT = engL[e][i], engS[e][i]
                    iBull, iBear = invBull[e][i], invBear[e][i]

                if USE_SLOT_D:
                    if lT and sT:
                        lT = sT = False
                    if sT and A.act:
                        A.act = False
                    if lT and B.act:
                        B.act = False
                elif USE_INV[e]:
                    if sT and A.act and iBear:
                        A.act = False
                    if lT and B.act and iBull:
                        B.act = False

                opL = False
                opS = False
                if not A.act and lT and (not B.act or not USE_GATE[e] or iBull):
                    open_trade(A, False, ep0, atr0, i, mult, mn, mx, fixed)
                    opL = True
                if not B.act and sT and (not A.act or not USE_GATE[e] or iBear):
                    open_trade(B, True, ep0, atr0, i, mult, mn, mx, fixed)
                    opS = True

                track(A, False, h[i], l[i])
                track(B, True, h[i], l[i])

                if opL:
                    events.append((i, e, r, "LONG", A.ep, A.sl, A.t1, A.t2, A.t3, A.hit1 or A.hit2, A.act))
                if opS:
                    events.append((i, e, r, "SHORT", B.ep, B.sl, B.t1, B.t2, B.t3, B.hit1 or B.hit2, B.act))

    if max_events is not None and len(events) > max_events:
        events = events[-max_events:]
    return events


# ============================================================
# EXCHANGE ADAPTERS (MEXC Futures primary, WEEX / Bybit fallback)
# ============================================================
MEXC_INT = {
    "1m": "Min1", "5m": "Min5", "15m": "Min15", "30m": "Min30",
    "1h": "Min60", "2h": "Hour2", "4h": "Hour4", "1d": "Day1", "1w": "Week1",
}
WEEX_INT = {
    "1m": "1m", "5m": "5m", "15m": "15m", "30m": "30m",
    "1h": "1h", "4h": "4h", "1d": "1d", "1w": "1w",
}
BYBIT_INT = {
    "1m": "1", "5m": "5", "15m": "15", "30m": "30",
    "1h": "60", "2h": "120", "4h": "240", "1d": "D", "1w": "W",
}


def http_get_json(url, timeout=15):
    req = urllib.request.Request(url, headers={
        "User-Agent": "Mozilla/5.0 (JK-Signal-Bot/1.0)",
        "Accept": "application/json",
    })
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def norm_symbol(raw):
    s = raw.strip().upper().replace("-", "").replace("/", "").replace("_", "")
    if s.endswith("USDT"):
        s = s[:-4]
    return s + "_USDT"


def display_symbol(sym):
    return sym.replace("_USDT", "/USDT")


def mexc_get(path, params=None, retries=3):
    qs = ("?" + urllib.parse.urlencode(params)) if params else ""
    url = "https://contract.mexc.com" + path + qs
    last_err = None
    for attempt in range(retries):
        try:
            return http_get_json(url, timeout=15)
        except Exception as e:
            last_err = e
            time.sleep(0.4 * (attempt + 1))
    raise last_err


def mexc_rows(d):
    # MEXC returns {"success": true, "data": {"time": [...], "open": [...], "high": [...], "low": [...], "close": [...], "vol": [...]}}
    ts = d.get("time") or []
    op = d.get("open") or []
    hi = d.get("high") or []
    lo = d.get("low") or []
    cl = d.get("close") or []
    vo = d.get("vol") or []
    out = []
    for k in range(len(ts)):
        t_ms = int(ts[k])
        if t_ms < 10000000000:
            t_ms *= 1000
        out.append([t_ms, float(op[k]), float(hi[k]), float(lo[k]), float(cl[k]), float(vo[k])])
    out.sort(key=lambda r: r[0])
    return out


def mexc_symbols_and_vol():
    js = mexc_get("/api/v1/contract/ticker")
    arr = js.get("data") if isinstance(js, dict) else None
    if not isinstance(arr, list):
        return [], {}
    vols = {}
    for item in arr:
        sym = str(item.get("symbol", "")).upper()
        if not sym.endswith("_USDT"):
            continue
        # filter out obvious leveraged/index if any; keep standard perpetuals with positive price/volume
        last_p = float(item.get("lastPrice") or 0.0)
        vol24 = float(item.get("amount24") or item.get("volume24") or 0.0)
        if last_p > 0.0:
            vols[sym] = vol24
    syms = sorted(vols.keys())
    return syms, vols


def mexc_klines(sym, tf, limit):
    mi = MEXC_INT.get(tf)
    if not mi:
        return []
    tf_s = TF_MIN[tf] * 60
    end = int(time.time())
    start = end - max(limit + 20, 120) * tf_s
    js = mexc_get("/api/v1/contract/kline/" + sym, {"interval": mi, "start": start, "end": end})
    d = js.get("data") if isinstance(js, dict) else None
    if not isinstance(d, dict):
        return []
    rows = mexc_rows(d)
    if len(rows) > limit:
        rows = rows[-limit:]
    return rows


def weex_symbols():
    js = http_get_json("https://api-contract.weex.com/capi/v2/market/tickers", timeout=15)
    arr = js.get("data") if isinstance(js, dict) else (js if isinstance(js, list) else [])
    out = []
    for it in arr:
        raw = str(it.get("symbol", "")).upper()
        if raw.endswith("USDT") and "USDT_" not in raw:
            out.append(raw[:-4] + "_USDT")
    return sorted(set(out))


def weex_klines(sym, tf, limit):
    wi = WEEX_INT.get(tf)
    if not wi:
        return []
    raw_sym = sym.replace("_USDT", "USDT").lower()
    qs = urllib.parse.urlencode({"symbol": raw_sym, "granularity": wi, "limit": min(limit, 1000)})
    js = http_get_json("https://api-contract.weex.com/capi/v2/market/candles?" + qs, timeout=15)
    arr = js.get("data") if isinstance(js, dict) else (js if isinstance(js, list) else [])
    out = []
    for r in arr:
        if len(r) >= 6:
            t_ms = int(r[0])
            if t_ms < 10000000000:
                t_ms *= 1000
            out.append([t_ms, float(r[1]), float(r[2]), float(r[3]), float(r[4]), float(r[5])])
    out.sort(key=lambda x: x[0])
    return out[-limit:] if len(out) > limit else out


def bybit_symbols():
    js = http_get_json("https://api.bybit.com/v5/market/tickers?category=linear", timeout=15)
    lst = ((js.get("result") or {}).get("list")) if isinstance(js, dict) else []
    out = []
    for it in lst:
        s = str(it.get("symbol", "")).upper()
        if s.endswith("USDT"):
            out.append(s[:-4] + "_USDT")
    return sorted(set(out))


def bybit_klines(sym, tf, limit):
    bi = BYBIT_INT.get(tf)
    if not bi:
        return []
    raw_sym = sym.replace("_USDT", "USDT")
    qs = urllib.parse.urlencode({"category": "linear", "symbol": raw_sym, "interval": bi, "limit": min(limit, 1000)})
    js = http_get_json("https://api.bybit.com/v5/market/kline?" + qs, timeout=15)
    lst = ((js.get("result") or {}).get("list")) if isinstance(js, dict) else []
    out = []
    for r in lst:
        if len(r) >= 6:
            out.append([int(r[0]), float(r[1]), float(r[2]), float(r[3]), float(r[4]), float(r[5])])
    out.sort(key=lambda x: x[0])
    return out[-limit:] if len(out) > limit else out


def get_symbols():
    vols = {}
    syms = []
    if SYMBOLS_ENV:
        syms = [norm_symbol(x) for x in SYMBOLS_ENV.split(",") if x.strip()]
    else:
        try:
            syms, vols = mexc_symbols_and_vol()
        except Exception as e:
            print("[WARN] MEXC ticker list failed:", e)
        if not syms and FALLBACK_SOURCE == "weex":
            try:
                syms = weex_symbols()
            except Exception as e:
                print("[WARN] WEEX ticker list failed:", e)
        if not syms:
            try:
                syms = bybit_symbols()
            except Exception as e:
                print("[WARN] Bybit ticker list failed:", e)
    if TOP_N_COINS > 0 and len(syms) > TOP_N_COINS:
        if vols:
            syms = sorted(syms, key=lambda s: -vols.get(s, 0.0))[:TOP_N_COINS]
        else:
            syms = syms[:TOP_N_COINS]
    return syms


def fetch_klines(sym, tf, limit):
    sources = [DATA_SOURCE]
    if FALLBACK_SOURCE and FALLBACK_SOURCE != DATA_SOURCE:
        sources.append(FALLBACK_SOURCE)
    if "bybit" not in sources:
        sources.append("bybit")
    for src in sources:
        try:
            if src == "mexc":
                rows = mexc_klines(sym, tf, limit)
            elif src == "weex":
                rows = weex_klines(sym, tf, limit)
            elif src == "bybit":
                rows = bybit_klines(sym, tf, limit)
            else:
                rows = []
            if rows and len(rows) >= 30:
                return rows
        except Exception:
            continue
    return []


def closed_only_rows(rows, tf, now_ms=None):
    if not rows:
        return []
    if now_ms is None:
        now_ms = int(time.time() * 1000)
    tf_ms = TF_MIN[tf] * 60000
    return [r for r in rows if int(r[0]) + tf_ms <= now_ms]


# ============================================================
# NOTIFICATIONS (Telegram + ntfy)
# ============================================================
def tg_only(text):
    if not TELEGRAM_TOKEN or not TELEGRAM_CHAT_ID:
        return False
    url = f"https://api.telegram.org/bot{TELEGRAM_TOKEN}/sendMessage"
    payload = json.dumps({
        "chat_id": TELEGRAM_CHAT_ID,
        "text": text,
        "disable_web_page_preview": True,
    }).encode("utf-8")
    req = urllib.request.Request(url, data=payload, headers={"Content-Type": "application/json"})
    try:
        with urllib.request.urlopen(req, timeout=15) as resp:
            body = json.loads(resp.read().decode("utf-8"))
            return bool(body.get("ok"))
    except Exception as e:
        print("[ERROR] Telegram send failed:", e)
        return False


def ntfy_send(text, title="JK Signal Engine"):
    if not NTFY_TOPIC:
        return False
    url = f"{NTFY_SERVER}/{urllib.parse.quote(NTFY_TOPIC)}"
    req = urllib.request.Request(url, data=text.encode("utf-8"), headers={
        "Title": title,
        "Priority": "default",
    })
    try:
        with urllib.request.urlopen(req, timeout=15) as resp:
            return 200 <= resp.status < 300
    except Exception as e:
        print("[ERROR] ntfy send failed:", e)
        return False


def notify(text, title="JK Signal Engine"):
    r1 = tg_only(text)
    r2 = ntfy_send(text, title=title)
    return r1 or r2


def get_chat_id():
    if not TELEGRAM_TOKEN:
        print("Set TELEGRAM_TOKEN first.")
        return
    url = f"https://api.telegram.org/bot{TELEGRAM_TOKEN}/getUpdates"
    js = http_get_json(url, timeout=15)
    chats = {}
    for upd in js.get("result", []):
        msg = upd.get("message") or upd.get("channel_post") or upd.get("my_chat_member", {}).get("chat")
        if not msg:
            continue
        chat = msg.get("chat") if "chat" in msg else msg
        if chat and "id" in chat:
            cid = chat["id"]
            title = chat.get("title") or chat.get("username") or chat.get("first_name") or ""
            chats[cid] = (chat.get("type", ""), title)
    if not chats:
        print("No chats found yet. Send a message to your bot/channel first, then run --get-chat-id.")
        return
    for cid, (ctype, title) in chats.items():
        print(f"chat_id={cid}  type={ctype}  title={title}")


# ============================================================
# STATE / DEDUP MEMORY
# ============================================================
def load_state():
    if not os.path.exists(STATE_FILE):
        return {"sent": {}}
    try:
        with open(STATE_FILE, "r", encoding="utf-8") as f:
            data = json.load(f)
            if isinstance(data, dict) and isinstance(data.get("sent"), dict):
                return data
    except Exception:
        pass
    return {"sent": {}}


def save_state(state):
    # prune old entries (> 14 days) so file stays tiny
    cutoff = int(time.time()) - 14 * 86400
    sent = state.get("sent", {})
    pruned = {k: v for k, v in sent.items() if int(v if isinstance(v, (int, float)) else v.get("ts", 0)) >= cutoff}
    state["sent"] = pruned
    tmp = STATE_FILE + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(state, f, indent=2, sort_keys=True)
    os.replace(tmp, STATE_FILE)


# ============================================================
# SIGNAL EVALUATION & FORMATTING
# ============================================================
def fmt_px(px):
    if px is None or not math.isfinite(px):
        return "-"
    apx = abs(px)
    if apx >= 1000:
        return f"{px:,.2f}"
    if apx >= 10:
        return f"{px:.3f}"
    if apx >= 0.1:
        return f"{px:.4f}"
    if apx >= 0.001:
        return f"{px:.6f}"
    return f"{px:.8f}"


def fmt_utc(ms):
    dt = datetime.fromtimestamp(int(ms) / 1000.0, tz=timezone.utc)
    return dt.strftime("%Y-%m-%d %H:%M UTC")


def tf_label(tf):
    return tf.upper()


def evaluate_symbol_tf(sym, tf, now_ts=None):
    if now_ts is None:
        now_ts = time.time()
    now_ms = int(now_ts * 1000)
    tfmin = TF_MIN[tf]
    tf_ms = tfmin * 60000

    raw_rows = fetch_klines(sym, tf, CANDLE_LIMIT)
    rows = closed_only_rows(raw_rows, tf, now_ms=now_ms)
    if len(rows) < WARM_BARS + 5:
        return []

    htf_tf = None
    for cand_tf, cand_min in sorted(TF_MIN.items(), key=lambda x: x[1]):
        if cand_min == tf_to_htf_minutes(tfmin) and cand_tf in MEXC_INT:
            htf_tf = cand_tf
            break

    htf_rows = []
    if htf_tf:
        htf_rows = closed_only_rows(fetch_klines(sym, htf_tf, 250), htf_tf, now_ms=now_ms)

    D = {
        "t": [r[0] for r in rows],
        "o": [r[1] for r in rows],
        "h": [r[2] for r in rows],
        "l": [r[3] for r in rows],
        "c": [r[4] for r in rows],
        "v": [r[5] for r in rows],
    }
    H = build_htf_full(htf_rows)
    hE, hV, hA, hB, hBr = align_htf(D["t"], tf_ms, H)
    D["hEma"], D["hVol"], D["hAvg"], D["hBull"], D["hBear"] = hE, hV, hA, hB, hBr

    events = simulate(D, tfmin, tf=tf)
    last_idx = len(rows) - 1
    min_idx = max(WARM_BARS, last_idx - MAX_SIGNAL_AGE_BARS)

    # Filter events on recent closed bar(s)
    recent = [ev for ev in events if min_idx <= ev[0] <= last_idx]
    if not recent:
        return []

    # Group by bar index; only look at the latest bar that has alertable signals
    latest_sig_bar = max(ev[0] for ev in recent)
    bar_evs = [ev for ev in recent if ev[0] == latest_sig_bar]

    alertable = []
    for ev in bar_evs:
        _, eng_i, runner_id, side, ep, sl, tp1, tp2, tp3, stale, active = ev
        if not ENG_ALERT[eng_i]:
            continue
        if runner_id == 4 and not ALERT_SLOT_C:
            continue
        if SKIP_STALE and (stale or not active):
            continue
        risk = abs(ep - sl)
        if risk <= 0.0:
            continue
        rr1 = abs(tp1 - ep) / risk
        if rr1 < MIN_RR_TO_TP1:
            continue
        alertable.append(ev)

    if not alertable:
        return []

    sides = {ev[3] for ev in alertable}
    if BLOCK_OPPOSITE_SAME_TF and len(sides) > 1:
        return []

    # Deduplicate by (engine, side) keeping first runner
    chosen = {}
    for ev in alertable:
        key = (ev[1], ev[3])
        if key not in chosen:
            chosen[key] = ev

    bar_open_ms = int(rows[latest_sig_bar][0])
    bar_close_ms = bar_open_ms + tf_ms
    close_px = float(rows[latest_sig_bar][4])

    results = []
    for (eng_i, side), ev in chosen.items():
        _, _, runner_id, _, ep, sl, tp1, tp2, tp3, _, _ = ev
        risk = abs(ep - sl)
        rr1 = abs(tp1 - ep) / risk if risk > 0 else 0.0
        rr2 = abs(tp2 - ep) / risk if risk > 0 else 0.0
        rr3 = abs(tp3 - ep) / risk if risk > 0 else 0.0
        results.append({
            "sym": sym,
            "pair": display_symbol(sym),
            "tf": tf,
            "engine": ENG_NAMES[eng_i],
            "runner": runner_id,
            "side": side,
            "bar_open_ms": bar_open_ms,
            "bar_close_ms": bar_close_ms,
            "close_px": close_px,
            "entry": ep,
            "sl": sl,
            "tp1": tp1,
            "tp2": tp2,
            "tp3": tp3,
            "rr1": rr1,
            "rr2": rr2,
            "rr3": rr3,
        })
    return results


def format_alert(sig):
    arrow = "🟢" if sig["side"] == "LONG" else "🔴"
    slot_txt = f" (R{sig['runner']})" if sig["runner"] != 0 else ""
    lines = [
        f"{arrow} *{sig['pair']}* | *{tf_label(sig['tf'])}* | *{sig['side']}*",
        f"Engine: *{sig['engine']}*{slot_txt}",
        f"Close: `{fmt_px(sig['close_px'])}` | Entry: `{fmt_px(sig['entry'])}`",
        f"SL: `{fmt_px(sig['sl'])}`",
        f"TP1: `{fmt_px(sig['tp1'])}` ({sig['rr1']:.2f}R)",
        f"TP2: `{fmt_px(sig['tp2'])}` ({sig['rr2']:.2f}R)",
        f"TP3: `{fmt_px(sig['tp3'])}` ({sig['rr3']:.2f}R)",
        f"Candle Close: {fmt_utc(sig['bar_close_ms'])}",
    ]
    return "\n".join(lines)


# ============================================================
# SCAN RUNNER
# ============================================================
def run_scan_once(ignore_seen=False, max_age_sec=None, send_summary=False):
    now_ts = time.time()
    syms = get_symbols()
    if not syms:
        print("[WARN] No symbols fetched.")
        return 0
    valid_tfs = [t for t in TIMEFRAMES if t in TF_MIN]
    if not valid_tfs:
        print("[WARN] No valid timeframes configured.")
        return 0

    state = load_state()
    sent_map = state.setdefault("sent", {})

    tasks = [(s, tf) for s in syms for tf in valid_tfs]
    found = []
    errors = 0

    with ThreadPoolExecutor(max_workers=MAX_WORKERS) as ex:
        futs = {ex.submit(evaluate_symbol_tf, s, tf, now_ts): (s, tf) for s, tf in tasks}
        for fut in as_completed(futs):
            s, tf = futs[fut]
            try:
                sigs = fut.result()
                for sig in sigs:
                    found.append(sig)
            except Exception as e:
                errors += 1
                print(f"[WARN] {s} {tf}: {e}")

    # Sort deterministically: TF order, symbol, engine, side
    tf_rank = {t: idx for idx, t in enumerate(valid_tfs)}
    found.sort(key=lambda x: (tf_rank.get(x["tf"], 99), x["sym"], x["engine"], x["side"]))

    sent_count = 0
    for sig in found:
        age_sec = max(0.0, now_ts - (sig["bar_close_ms"] / 1000.0))
        if max_age_sec is not None and age_sec > max_age_sec:
            continue
        dedup_key = f"{sig['sym']}|{sig['tf']}|{sig['engine']}|{sig['side']}|{sig['bar_close_ms']}"
        if not ignore_seen and dedup_key in sent_map:
            continue
        msg = format_alert(sig)
        if notify(msg, title=f"{sig['pair']} {tf_label(sig['tf'])} {sig['side']}"):
            sent_map[dedup_key] = int(now_ts)
            sent_count += 1
            print(f"[SENT] {dedup_key}")
            time.sleep(0.15)

    save_state(state)

    if send_summary:
        ts_str = datetime.fromtimestamp(now_ts, tz=timezone.utc).strftime("%Y-%m-%d %H:%M UTC")
        summary = (
            f"JK Scan Complete ({ts_str})\n"
            f"Coins: {len(syms)} | TFs: {','.join(tf_label(t) for t in valid_tfs)}\n"
            f"Signals matched: {len(found)} | Sent: {sent_count} | Errors: {errors}"
        )
        notify(summary, title="JK Scan Summary")

    print(f"[DONE] scanned={len(tasks)} matched={len(found)} sent={sent_count} errors={errors}")
    return sent_count


def run_forever(once=False):
    if once:
        run_scan_once(
            ignore_seen=FORCE_RESCAN,
            max_age_sec=ONCE_WINDOW_SEC,
            send_summary=SCAN_SUMMARY,
        )
        return

    print(f"[START] JK Signal Bot | source={DATA_SOURCE} | tfs={TIMEFRAMES} | poll={POLL_SECONDS}s")
    while True:
        t0 = time.time()
        try:
            run_scan_once(
                ignore_seen=FORCE_RESCAN,
                max_age_sec=None,
                send_summary=SCAN_SUMMARY,
            )
        except Exception as e:
            print("[ERROR] scan loop:", e)
        elapsed = time.time() - t0
        sleep_for = max(5.0, POLL_SECONDS - elapsed)
        time.sleep(sleep_for)


def check(sym_raw, tf_raw):
    sym = norm_symbol(sym_raw)
    tf = tf_raw.lower()
    if tf not in TF_MIN:
        print(f"Unsupported timeframe: {tf}")
        return
    sigs = evaluate_symbol_tf(sym, tf, time.time())
    if not sigs:
        print(f"No active alertable signals on latest closed {tf_label(tf)} bar for {display_symbol(sym)}.")
        return
    for s in sigs:
        print(format_alert(s))
        print("-" * 40)


def list_symbols():
    syms = get_symbols()
    print(f"Total symbols ({len(syms)}):")
    for s in syms:
        print(" ", display_symbol(s))


# ============================================================
# HEALTH SERVER (for Render / Railway / Fly / VPS keep-alive)
# ============================================================
class _HealthHandler(BaseHTTPRequestHandler):
    def do_GET(self):
        body = b"OK - JK Signal Engine"
        self.send_response(200)
        self.send_header("Content-Type", "text/plain; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def log_message(self, format, *args):
        return


def start_health_server():
    try:
        srv = HTTPServer(("0.0.0.0", PORT), _HealthHandler)
        th = threading.Thread(target=srv.serve_forever, daemon=True)
        th.start()
        print(f"[HEALTH] Listening on 0.0.0.0:{PORT}")
    except Exception as e:
        print("[WARN] Health server not started:", e)


# ============================================================
# RESEARCH: STUDY (5-minute live candle replay)
#   - Signal formation & stability (close-confirmed vs early scans)
#   - Next-candle survival (does the signal survive the next bar without immediate SL?)
#   - Signal chase / RR left at alert time
#   - HTF + LTF price/candle momentum confirmation (1h=15m+5m, 2h=1h+30m, 4h=2h+1h, 1d=12h+4h, 1w=3d+1d)
# ------------------------------------------------------------
STUDY_DAYS = int(os.environ.get("STUDY_DAYS", "14"))
STUDY_COINS = int(os.environ.get("STUDY_COINS", "12"))
STUDY_TFS = [x.strip().lower() for x in os.environ.get("STUDY_TFS", "1h,2h,4h,1d,1w").split(",") if x.strip()]
STUDY_MIN_CHASE_R = float(os.environ.get("STUDY_MIN_CHASE_R", "0.0"))
STUDY_MAX_CHASE_R = float(os.environ.get("STUDY_MAX_CHASE_R", "0.75"))


def _in_chase_band(mr, min_r, max_r):
    if mr != mr:
        return False
    return (mr >= min_r) and (mr <= max_r)
STUDY_WINDOW = 420
STUDY_SIM = 300
STUDY_RULES = {
    "1h": [1, 2, 3, 4, 6],
    "2h": [1, 2, 3, 6, 12],
    "4h": [1, 3, 6, 12, 24],
    "1d": [1, 3, 6, 12, 24],
    "1w": [1, 3, 6, 12, 24],
}

LTF_MOM_MAP = {
    "1h": ("15m", "5m"),
    "2h": ("1h", "30m"),
    "4h": ("2h", "1h"),
    "1d": ("12h", "4h"),
    "1w": ("3d", "1d"),
}

_SUB_TF_SEC = {
    "5m": 300,
    "15m": 900,
    "30m": 1800,
    "1h": 3600,
    "2h": 7200,
    "4h": 14400,
    "12h": 43200,
    "1d": 86400,
    "3d": 259200,
}

_SUB_TF_MEXC = {
    "5m": "Min5",
    "15m": "Min15",
    "30m": "Min30",
    "1h": "Min60",
    "2h": "Hour2",
    "4h": "Hour4",
    "12h": "Hour12",
    "1d": "Day1",
    "3d": "Day3",
}


def _fetch_sub_klines(sym, sub_tf, start_sec, end_sec):
    sec = _SUB_TF_SEC[sub_tf]
    mi = _SUB_TF_MEXC[sub_tf]
    out = {}
    a = int(start_sec)
    b_end = int(end_sec)
    while a < b_end:
        b = min(b_end, a + 900 * sec)
        try:
            js = mexc_get("/api/v1/contract/kline/" + sym, {"interval": mi, "start": a, "end": b})
            d = js.get("data") if isinstance(js, dict) else None
            if isinstance(d, dict) and d.get("time"):
                for r in mexc_rows(d):
                    out[int(r[0]) // 1000] = r
        except Exception:
            pass
        a = b
    return out


def _candle_dir(r):
    if not r or len(r) < 5:
        return 0
    diff = float(r[4]) - float(r[1])
    if diff > 0:
        return 1
    if diff < 0:
        return -1
    return 0


def _ltf_combo_confirm(sub_map, tf, t_open_ms, t_close_ms, side):
    pair = LTF_MOM_MAP.get(tf)
    if not pair:
        return False, False
    want = 1 if side == "LONG" else -1
    t1_tf, t2_tf = pair
    s1 = _SUB_TF_SEC[t1_tf]
    s2 = _SUB_TF_SEC[t2_tf]
    c_end = int(t_close_ms) // 1000
    c_start = int(t_open_ms) // 1000

    m1 = sub_map.get(t1_tf, {})
    m2 = sub_map.get(t2_tf, {})

    r1 = m1.get(c_end - s1)
    if r1 is None:
        ks1 = [k for k in m1 if c_start <= k < c_end]
        if ks1:
            r1 = m1[max(ks1)]

    r2 = m2.get(c_end - s2)
    if r2 is None:
        ks2 = [k for k in m2 if c_start <= k < c_end]
        if ks2:
            r2 = m2[max(ks2)]

    d1 = _candle_dir(r1)
    d2 = _candle_dir(r2)
    ok1 = (d1 == want)
    ok2 = (d2 == want)
    return (ok1 and ok2), (ok1 or ok2)


def _metrics(e, price):
    ep, sl, tp3 = e[4], e[5], e[8]
    risk = abs(ep - sl)
    if risk <= 0:
        return NAN, NAN
    if e[3] == "LONG":
        moved = (price - ep) / risk
        rr = (tp3 - price) / risk
    else:
        moved = (ep - price) / risk
        rr = (price - tp3) / risk
    return moved, rr


def _study_one(args):
    sym, tf, hist, htf_rows, sub_map, now_ms = args
    tf_s = TF_MIN[tf] * 60
    tf_ms = tf_s * 1000
    tfmin = TF_MIN[tf]
    nsnap = max(1, tf_s // 300)
    need_hist = STUDY_WINDOW + 40
    if len(hist) < need_hist:
        return []
    period_start = (int(now_ms // 1000) - STUDY_DAYS * 86400) // tf_s * tf_s
    last_closed = (int(now_ms) // tf_ms) * tf_ms - tf_ms
    ncand = (last_closed // 1000 - period_start) // tf_s + 1
    if ncand <= 0:
        return []
    m5 = sub_map.get("5m", {})
    if not m5:
        return []
    H = build_htf_full(htf_rows)
    groups = {}
    for k in range(ncand):
        s0 = period_start + k * tf_s
        for j in range(nsnap):
            r = m5.get(s0 + j * 300)
            if r is not None:
                groups.setdefault(k, []).append(r)
    base = {"t": [x[0] for x in hist], "o": [x[1] for x in hist], "h": [x[2] for x in hist],
            "l": [x[3] for x in hist], "c": [x[4] for x in hist], "v": [x[5] for x in hist]}
    cand_snaps = {}
    sim_base = {k: list(v) for k, v in base.items()}
    for k in range(ncand):
        g = groups.get(k)
        if not g or len(g) != nsnap:
            continue
        t_open = (period_start + k * tf_s) * 1000
        o0 = g[0][1]
        hh, ll, vv = -1e300, 1e300, 0.0
        snaps = []
        for j, r in enumerate(g):
            hh, ll, vv = max(hh, r[2]), min(ll, r[3]), vv + r[5]
            D = {key: sim_base[key][-(STUDY_WINDOW - 1):] for key in sim_base}
            D["t"].append(t_open); D["o"].append(o0); D["h"].append(hh); D["l"].append(ll); D["c"].append(r[4]); D["v"].append(vv)
            hE, hV, hA, hB, hBr = align_htf(D["t"], tf_ms, H)
            lE, lV, lA, lB, lBr = align_htf([t_open], (j + 1) * 300000, H)
            hE[-1], hV[-1], hA[-1], hB[-1], hBr[-1] = lE[0], lV[0], lA[0], lB[0], lBr[0]
            D["hEma"], D["hVol"], D["hAvg"], D["hBull"], D["hBear"] = hE, hV, hA, hB, hBr
            ev = simulate(D, tfmin, tf, STUDY_SIM)
            last_i = len(D["c"]) - 1
            sig = {}
            for e in ev:
                if e[0] == last_i and ENG_ALERT[e[1]] and not (e[2] == 4 and not ALERT_SLOT_C):
                    key = (e[1], e[3])
                    if key not in sig:
                        sig[key] = (e, bool(e[9] or not e[10]), r[4])
            snaps.append(sig)
        cand_snaps[k] = (t_open, snaps)
        sim_base["t"].append(t_open); sim_base["o"].append(o0); sim_base["h"].append(hh); sim_base["l"].append(ll)
        sim_base["c"].append(g[-1][4]); sim_base["v"].append(vv)

    out = []
    for k in sorted(cand_snaps):
        t_open, snaps = cand_snaps[k]
        t_close = t_open + tf_ms
        next_info = cand_snaps.get(k + 1)
        keys = set()
        for sg in snaps:
            keys |= set(sg)
        for key in keys:
            exists = [key in sg for sg in snaps]
            valid = [(key in sg and not sg[key][1]) for sg in snaps]
            alive = exists[-1]
            e_eng, side = key[0], key[1]
            ltf_both, _ = _ltf_combo_confirm(sub_map, tf, t_open, t_close, side)
            next_surv = False
            if next_info is not None:
                _, n_snaps = next_info
                if n_snaps:
                    first_n = n_snaps[0]
                    if key in first_n:
                        ne, n_stale, n_px = first_n[key]
                        sl_px = ne[5]
                        sl_hit_first = (n_px <= sl_px) if side == "LONG" else (n_px >= sl_px)
                        next_surv = (not n_stale) and (not sl_hit_first)
                    else:
                        any_e = next((sg[key][0] for sg in snaps if key in sg), None)
                        if any_e is not None:
                            sl_px = any_e[5]
                            n_px = next(iter(first_n.values()))[2] if first_n else any_e[4]
                            next_surv = (n_px > sl_px) if side == "LONG" else (n_px < sl_px)
            if valid[-1]:
                e, _, price = snaps[-1][key]
                mr, rr = _metrics(e, price)
                if _in_chase_band(mr, STUDY_MIN_CHASE_R, STUDY_MAX_CHASE_R):
                    out.append((tf, e_eng, side, 0, alive, next_surv, mr, rr, nsnap * 5, ltf_both))
                    if next_surv:
                        out.append((tf, e_eng, side, -2, alive, next_surv, mr, rr, nsnap * 5, ltf_both))
                        out.append((tf, e_eng, side, -3, alive, next_surv, mr, rr, nsnap * 5, ltf_both))
            for m in STUDY_RULES.get(tf, []):
                streak = 0
                for j in range(nsnap):
                    streak = streak + 1 if valid[j] else 0
                    if streak == m:
                        e, _, price = snaps[j][key]
                        mr, rr = _metrics(e, price)
                        if _in_chase_band(mr, STUDY_MIN_CHASE_R, STUDY_MAX_CHASE_R):
                            out.append((tf, e_eng, side, m, alive, next_surv, mr, rr, (j + 1) * 5, ltf_both))
                        break
            if alive:
                out.append((tf, e_eng, side, -1, True, next_surv, NAN, NAN, (exists.index(True) + 1) * 5, ltf_both))
    return out


def _med(x):
    x = [v for v in x if v == v]
    if not x:
        return NAN
    x = sorted(x)
    return x[len(x) // 2] if len(x) % 2 else (x[len(x) // 2 - 1] + x[len(x) // 2]) / 2.0


def study_report(recs, ncoins):
    lines = []
    for tf in STUDY_TFS:
        pair = LTF_MOM_MAP.get(tf, ("?", "?"))
        lines.append("STUDY %s (LTF check: %s+%s | chase %.2fR..%.2fR) | %d coins | %d days | MEXC | scan = every 5 min" % (
            tf_label(tf), pair[0], pair[1], STUDY_MIN_CHASE_R, STUDY_MAX_CHASE_R, ncoins, STUDY_DAYS))
        tf_min = TF_MIN[tf]
        for e in range(3):
            lines.append("%s" % ENG_NAMES[e])
            tm = [r for r in recs if r[0] == tf and r[1] == e and r[3] == -1]
            if tm:
                ltf_ok_cnt = sum(1 for r in tm if r[9])
                lines.append("  signals alive at close: %d (LTF align %d/%d) | first seen (median) at minute %g of %d" % (
                    len(tm), ltf_ok_cnt, len(tm), _med([r[8] for r in tm]), tf_min))
            modes = [
                (0, "Close-Confirmed (Opt 1)"),
                (-2, "Next-Candle Surv (Opt 2)"),
                (-3, "Combo (Close + NextSurv)"),
            ] + [(m, "after %d scan%s (%dm)" % (m, "" if m == 1 else "s", m * 5)) for m in STUDY_RULES.get(tf, [])]
            for mode_id, label in modes:
                rr_ = [r for r in recs if r[0] == tf and r[1] == e and r[3] == mode_id]
                if not rr_:
                    continue
                alive = 100.0 * sum(1 for r in rr_ if r[4]) / len(rr_)
                surv = 100.0 * sum(1 for r in rr_ if r[5]) / len(rr_)
                ltf_pct = 100.0 * sum(1 for r in rr_ if r[9]) / len(rr_)
                lines.append("  %-26s alerts %3d (%.1f/day) | alive %3.0f%% | nextSurv %3.0f%% | LTF %3.0f%% | moved %.2fR | RR left %.2f" % (
                    label, len(rr_), len(rr_) / float(STUDY_DAYS), alive, surv, ltf_pct, _med([r[6] for r in rr_]), _med([r[7] for r in rr_])))
        lines.append("")
    lines.append("Opt 1=Close-Confirmed | Opt 2=Next-Candle Survived | Combo=Both | LTF=both sub-TF candles/momentum aligned.")
    return lines


def run_study():
    invalid = [tf for tf in STUDY_TFS if tf not in TF_MIN]
    if invalid:
        raise SystemExit("Unsupported STUDY_TFS: %s" % ", ".join(invalid))
    if DATA_SOURCE != "mexc":
        print("ERROR: the study needs DATA_SOURCE=mexc")
        sys.exit(1)
    now_ts = time.time()
    now_ms = int(now_ts * 1000)
    syms = get_symbols()
    if not syms:
        print("ERROR: no symbols from MEXC")
        sys.exit(1)
    vols = {}
    try:
        _, vols = mexc_symbols_and_vol()
    except Exception:
        pass
    top = sorted(syms, key=lambda x: -vol.get(x, 0))[:STUDY_COINS] if (vol := vols) else syms[:STUDY_COINS]
    hist_map = {}
    htf_map = {}
    starts = {}
    for tf in STUDY_TFS:
        tf_s = TF_MIN[tf] * 60
        starts[tf] = cur - int(STUDY_DAYS * 86400 // tf_s) * tf_s if (cur := int(now_ts)) else 0
    needed_subs = sorted({s for tf in STUDY_TFS for s in LTF_MOM_MAP.get(tf, ())})
    sub_by_sym = {sym: {} for sym in top}

    def _load_sym(sym):
        hm = {}
        htm = {}
        for tf in STUDY_TFS:
            hm[tf] = closed_only_rows(fetch_klines(sym, tf, STUDY_WINDOW + 60), tf, now_ms=now_ms)
            htf_tf = None
            for cand_tf, cand_min in sorted(TF_MIN.items(), key=lambda x: x[1]):
                if cand_min == tf_to_htf_minutes(TF_MIN[tf]) and cand_tf in MEXC_INT:
                    htf_tf = cand_tf
                    break
            htm[tf] = closed_only_rows(fetch_klines(sym, htf_tf, 250), htf_tf, now_ms=now_ms) if htf_tf else []
        sm = {}
        min_start = min(starts.values()) - 14400 if starts else int(now_ts) - STUDY_DAYS * 86400
        for stf in needed_subs:
            sm[stf] = _fetch_sub_klines(sym, stf, min_start, int(now_ts))
        return sym, hm, htm, sm

    with ThreadPoolExecutor(max_workers=MAX_WORKERS) as ex:
        for sym, hm, htm, sm in ex.map(_load_sym, top):
            hist_map[sym] = hm
            htf_map[sym] = htm
            sub_by_sym[sym] = sm

    tasks = [(sym, tf, hist_map[sym][tf], htf_map[sym][tf], sub_by_sym[sym], now_ms)
             for sym in top for tf in STUDY_TFS]
    print("%d (coin, timeframe) jobs; replaying every 5 minutes of %d days ..." % (len(tasks), STUDY_DAYS))
    recs = []
    with ThreadPoolExecutor(max_workers=MAX_WORKERS) as ex:
        for part in ex.map(_study_one, tasks):
            recs.extend(part)

    rep_lines = study_report(recs, len(top))
    text = "JKs Signal Engine:\n" + "\n".join(rep_lines)
    print(text)
    if TELEGRAM_TOKEN and TELEGRAM_CHAT_ID:
        # Telegram message limit is 4096 chars; split cleanly if needed
        chunk = ""
        for ln in text.splitlines(True):
            if len(chunk) + len(ln) > 3900:
                tg_only(chunk)
                chunk = ln
            else:
                chunk += ln
        if chunk:
            tg_only(chunk)
    elif NTFY_TOPIC:
        ntfy_send(text[:3900], title="JK Study Report")


# ============================================================
# RESEARCH: 2-LAYER BACKTEST (Pine Mode + Bot Mode + X)
#   - Layer 1 (PINE): raw Pine alertable signals (no bot skips)
#   - Layer 2 (BOT): signals after bot filters (SKIP_STALE, BLOCK_OPPOSITE_SAME_TF, etc.)
#   - X: entry price comparison (EN vs ALERT close vs next candle OPEN)
# ------------------------------------------------------------
BT_TFS = [x.strip().lower() for x in os.environ.get("BT_TFS", "1h,2h,4h,1d,1w").split(",") if x.strip()]
BT_COINS = int(os.environ.get("BT_COINS", "0"))
BT_FEE_PCT = float(os.environ.get("BT_FEE_PCT", "0.06"))
BT_CAPS = {"15m": 90, "1h": 365, "2h": 730, "4h": 1095, "1d": 1500, "1w": 3650}
BT_MIN_BARS = 100
BT_OUT_DIR = os.environ.get("BT_OUT_DIR", ".")
BT_LTF_CONFIRM = os.environ.get("BT_LTF_CONFIRM", "0") == "1"
BT_MIN_CHASE_R = float(os.environ.get("BT_MIN_CHASE_R", "0.0"))
BT_MAX_CHASE_R = float(os.environ.get("BT_MAX_CHASE_R", "0.75"))


def bt_fetch_hist(sym, tf, days, now_ts):
    tf_s = TF_MIN[tf] * 60
    mi = MEXC_INT[tf]
    end = int(now_ts)
    a = end - int(days * 86400)
    rows = {}
    while a < end:
        b = min(end, a + 900 * tf_s)
        js = mexc_get("/api/v1/contract/kline/" + sym, {"interval": mi, "start": a, "end": b})
        d = js.get("data") if isinstance(js, dict) else None
        if isinstance(d, dict) and d.get("time"):
            try:
                for r in mexc_rows(d):
                    rows[r[0]] = r
            except (ValueError, IndexError, TypeError, KeyError):
                pass
        a = b
    now_ms = int(now_ts * 1000)
    closed = [rows[k] for k in sorted(rows) if k + tf_s * 1000 <= now_ms]
    if len(closed) < BT_MIN_BARS:
        recent = fetch_klines(sym, tf, 1000)
        if recent:
            for row in recent:
                if row[0] + tf_s * 1000 <= now_ms:
                    rows[row[0]] = row
            closed = [rows[k] for k in sorted(rows) if k + tf_s * 1000 <= now_ms]
    return closed


def simulate_bt(D, tfmin, tf=None):
    n = len(D["c"])
    engL, engS, invBull, invBear, fBull, fBear = compute_engines(D, tfmin)
    atr = atr_rma(D["h"], D["l"], D["c"], ATR_LEN)
    mult, mn, mx = atr_params(tfmin)
    c, h, l = D["c"], D["h"], D["l"]
    runners = runners_for(tf)
    trades = {(e, r, s): Trd() for e in range(3) for r, _ in runners for s in (0, 1)}
    cur = {}
    events = []
    for i in range(WARM_BARS, n):
        ep0, atr0 = c[i - 1], atr[i - 1]
        for e in range(3):
            if not ENGINE_ON[e]:
                continue
            for r, fixed in runners:
                if fixed is None and atr0 != atr0:
                    continue
                A, B = trades[(e, r, 0)], trades[(e, r, 1)]
                if r == 4:
                    pA, pB = trades[(e, 0, 0)], trades[(e, 0, 1)]
                    lT = engL[e][i] and not (pA.act and pA.bi == i)
                    sT = engS[e][i] and not (pB.act and pB.bi == i)
                    iBull, iBear = fBull[e][i], fBear[e][i]
                else:
                    lT, sT = engL[e][i], engS[e][i]
                    iBull, iBear = invBull[e][i], invBear[e][i]
                if USE_SLOT_D:
                    if lT and sT:
                        lT = sT = False
                    if sT and A.act:
                        A.act = False
                        if (e, r, 0) in cur:
                            cur[(e, r, 0)][12] = i
                    if lT and B.act:
                        B.act = False
                        if (e, r, 1) in cur:
                            cur[(e, r, 1)][12] = i
                elif USE_INV[e]:
                    if sT and A.act and iBear:
                        A.act = False
                        if (e, r, 0) in cur:
                            cur[(e, r, 0)][12] = i
                    if lT and B.act and iBull:
                        B.act = False
                        if (e, r, 1) in cur:
                            cur[(e, r, 1)][12] = i
                opL = opS = False
                if not A.act and lT and (not B.act or not USE_GATE[e] or iBull):
                    open_trade(A, False, ep0, atr0, i, mult, mn, mx, fixed)
                    opL = True
                if not B.act and sT and (not A.act or not USE_GATE[e] or iBear):
                    open_trade(B, True, ep0, atr0, i, mult, mn, mx, fixed)
                    opS = True
                track(A, False, h[i], l[i])
                track(B, True, h[i], l[i])
                if opL:
                    ev = [i, e, r, "LONG", A.ep, A.sl, A.t1, A.t2, A.t3, A.hit1 or A.hit2, A.act, fixed, None]
                    cur[(e, r, 0)] = ev
                    events.append(ev)
                if opS:
                    ev = [i, e, r, "SHORT", B.ep, B.sl, B.t1, B.t2, B.t3, B.hit1 or B.hit2, B.act, fixed, None]
                    cur[(e, r, 1)] = ev
                    events.append(ev)
    return events


def trade_outcome(D, i, side, ep0, sl0, t1, t2, t3, entry, kill, policy):
    h, l, c = D["h"], D["l"], D["c"]
    n = len(c)
    long_ = side == "LONG"
    horizon = min(kill - 1, n - 1) if kill is not None else n - 1
    risk = abs(entry - sl0)
    if risk < 1e-12 * max(1.0, abs(entry)):
        return None
    sgn = 1.0 if long_ else -1.0

    def R(p):
        return sgn * (p - entry) / risk

    def thirds(stage, exit_p, kind):
        if kind == "TP3":
            return (R(t1) + R(t2) + R(t3)) / 3.0
        if stage == 0:
            return R(exit_p)
        if stage == 1:
            return (R(t1) + 2.0 * R(exit_p)) / 3.0
        return (R(t1) + R(t2) + R(exit_p)) / 3.0

    stage, stop = 0, sl0
    for j in range(i + 1, horizon + 1):
        hi, lo = h[j], l[j]
        r1 = hi >= t1 if long_ else lo <= t1
        r2 = hi >= t2 if long_ else lo <= t2
        r3 = hi >= t3 if long_ else lo <= t3
        if policy == "script":
            if r1 and stage < 1:
                stage, stop = 1, ep0
            if r2 and stage < 2:
                stage, stop = 2, t1
            sh = lo <= stop if long_ else hi >= stop
            if r3 or sh:
                kind = "TP3" if r3 else ("SL", "BE", "TP2s")[stage]
                px = t3 if r3 else stop
                return kind, (3 if r3 else stage), j, R(px), thirds(stage, px, kind)
        else:
            if (lo <= stop) if long_ else (hi >= stop):
                kind = ("SL", "BE", "TP2s")[stage]
                return kind, stage, j, R(stop), thirds(stage, stop, kind)
            moved = False
            if r1 and stage < 1:
                stage, stop, moved = 1, ep0, True
            if r2 and stage < 2:
                stage, stop, moved = 2, t1, True
            if r3:
                return "TP3", 3, j, R(t3), thirds(2, t3, "TP3")
            if moved and ((lo <= stop) if long_ else (hi >= stop)):
                kind = ("SL", "BE", "TP2s")[stage]
                return kind, stage, j, R(stop), thirds(stage, stop, kind)
    if kill is not None:
        px = c[horizon]
        return "FLIP", stage, horizon, R(px), thirds(stage, px, "FLIP")
    return "OPEN", stage, n - 1, 0.0, 0.0


def bt_compute(args):
    sym, name, tf, rows, htf_rows, sub_map = args if len(args) == 6 else (*args, {})
    sub_map = sub_map or {}
    tfmin = TF_MIN[tf]
    tf_ms = tfmin * 60000
    D = {"t": [int(r[0]) for r in rows], "o": [r[1] for r in rows], "h": [r[2] for r in rows],
         "l": [r[3] for r in rows], "c": [r[4] for r in rows], "v": [r[5] for r in rows]}
    H = build_htf_full(htf_rows)
    D["hEma"], D["hVol"], D["hAvg"], D["hBull"], D["hBear"] = align_htf(D["t"], tf_ms, H)
    events = simulate_bt(D, tfmin, tf)
    by_bar = {}
    for ev in events:
        by_bar.setdefault(ev[0], []).append(ev)
    cnt = {"raw": 0, "stale": 0, "conflict": 0, "sent": 0, "open": 0, "invalid_risk": 0, "ltf_filtered": 0}
    out = []
    c, t = D["c"], D["t"]
    for i in sorted(by_bar):
        alertable = [e for e in by_bar[i] if ENG_ALERT[e[1]] and not (e[2] == 4 and not ALERT_SLOT_C)]
        if not alertable:
            continue
        cnt["raw"] += len(alertable)
        opposite_conflict = BLOCK_OPPOSITE_SAME_TF and len(set(e[3] for e in alertable)) > 1
        if opposite_conflict:
            cnt["conflict"] += 1
        kept, seen = [], set()
        if not opposite_conflict:
            for e in alertable:
                if SKIP_STALE and (e[9] or not e[10]):
                    cnt["stale"] += 1
                    continue
                if BT_LTF_CONFIRM:
                    t_open_ms = int(t[i])
                    t_close_ms = t_open_ms + tf_ms
                    both_ok, _ = _ltf_combo_confirm(sub_map, tf, t_open_ms, t_close_ms, e[3])
                    if not both_ok:
                        cnt["ltf_filtered"] += 1
                        continue
                key = (e[1], e[3])
                if key in seen:
                    continue
                seen.add(key)
                kept.append(e)
        first_pine_side = {}
        for e in alertable:
            first_pine_side.setdefault(e[3], e)
        first_bot_side = {}
        for e in kept:
            first_bot_side.setdefault(e[3], e)
        for e in alertable:
            side, ep0, sl0, t1, t2, t3 = e[3], e[4], e[5], e[6], e[7], e[8]
            alert_px = c[i]
            risk0 = abs(ep0 - sl0)
            if (not math.isfinite(risk0) or risk0 <= 1e-12 * max(1.0, abs(ep0), abs(sl0))
                    or not math.isfinite(alert_px) or not math.isfinite(ep0)):
                cnt["invalid_risk"] += 1
                continue
            moved_r = (alert_px - ep0) / risk0 * (1.0 if side == "LONG" else -1.0)
            if not ((moved_r >= BT_MIN_CHASE_R) and (moved_r <= BT_MAX_CHASE_R)):
                continue
            row = [tf, name, e[1], side, t[i], 1 if first_pine_side.get(side) is e else 0, ep0, sl0, t1, t2, t3, alert_px, 0]
            row.append(moved_r)
            ok = True
            open_px = D["o"][i + 1] if i + 1 < len(D["o"]) else alert_px
            for entry in (ep0, alert_px, open_px):
                st = trade_outcome(D, i, side, ep0, sl0, t1, t2, t3, entry, e[12], "strict")
                sc = trade_outcome(D, i, side, ep0, sl0, t1, t2, t3, entry, e[12], "script")
                if st is None or sc is None:
                    ok = False
                    break
                risk = abs(entry - sl0)
                cost = 2.0 * BT_FEE_PCT / 100.0 * entry / risk
                row += [st[0], st[1], t[st[2]], st[3], st[4], cost, sc[3]]
            if not ok:
                continue
            if row[14] == "OPEN":
                cnt["open"] += 1
            cnt["sent"] += 1
            out.append(tuple(row))
        for e in kept:
            side, ep0, sl0, t1, t2, t3 = e[3], e[4], e[5], e[6], e[7], e[8]
            alert_px = c[i]
            risk0 = abs(ep0 - sl0)
            if (not math.isfinite(risk0) or risk0 <= 1e-12 * max(1.0, abs(ep0), abs(sl0))
                    or not math.isfinite(alert_px) or not math.isfinite(ep0)):
                cnt["invalid_risk"] += 1
                continue
            moved_r = (alert_px - ep0) / risk0 * (1.0 if side == "LONG" else -1.0)
            if not ((moved_r >= BT_MIN_CHASE_R) and (moved_r <= BT_MAX_CHASE_R)):
                continue
            row = [tf, name, e[1], side, t[i], 1 if first_bot_side[side] is e else 0, ep0, sl0, t1, t2, t3, alert_px, 1]
            row.append(moved_r)
            ok = True
            open_px = D["o"][i + 1] if i + 1 < len(D["o"]) else alert_px
            for entry in (ep0, alert_px, open_px):
                st = trade_outcome(D, i, side, ep0, sl0, t1, t2, t3, entry, e[12], "strict")
                sc = trade_outcome(D, i, side, ep0, sl0, t1, t2, t3, entry, e[12], "script")
                if st is None or sc is None:
                    ok = False
                    break
                risk = abs(entry - sl0)
                cost = 2.0 * BT_FEE_PCT / 100.0 * entry / risk
                row += [st[0], st[1], t[st[2]], st[3], st[4], cost, sc[3]]
            if not ok:
                continue
            if row[14] == "OPEN":
                cnt["open"] += 1
            cnt["sent"] += 1
            out.append(tuple(row))
    return out, cnt


_BT_OFF = {"EN": 14, "ALERT": 21, "OPEN": 28}


def bt_stats(trs, model):
    o = _BT_OFF[model]
    done = [r for r in trs if r[o] != "OPEN"]
    n = len(done)
    if n == 0:
        return None
    cls = {}
    stage_cls = {}
    for r in done:
        c_name = r[o]
        stg = r[o + 1]
        cls[c_name] = cls.get(c_name, 0) + 1
        sk = f"{c_name}_s{stg}"
        stage_cls[sk] = stage_cls.get(sk, 0) + 1
    seq = sorted(done, key=lambda r: r[o + 2])
    net = [r[o + 3] - r[o + 5] for r in seq]
    nett = [r[o + 4] - r[o + 5] for r in seq]
    eq = peak = dd = 0.0
    streak = best_streak = 0
    for x in net:
        eq += x
        peak = max(peak, eq)
        dd = max(dd, peak - eq)
        streak = streak + 1 if x < 0 else 0
        best_streak = max(best_streak, streak)
    gp = sum(x for x in net if x > 0)
    gl = -sum(x for x in net if x < 0)
    w_r = {}
    for s_val in (0, 1, 2, 3):
        sub_s = [r[o + 3] - r[o + 5] for r in done if r[o + 1] == s_val]
        w_r[s_val] = (sum(sub_s) / n) if sub_s else 0.0
    return {
        "n": n, "cls": cls, "stage_cls": stage_cls, "w_r": w_r,
        "r1": 100.0 * sum(1 for r in done if r[o + 1] >= 1) / n,
        "r2": 100.0 * sum(1 for r in done if r[o + 1] >= 2) / n,
        "r3": 100.0 * sum(1 for r in done if r[o + 1] >= 3) / n,
        "win": 100.0 * sum(1 for x in net if x > 0) / n,
        "avg": sum(net) / n, "avg_t": sum(nett) / n,
        "avg_gross": sum(r[o + 3] for r in done) / n,
        "avg_script": sum(r[o + 6] - r[o + 5] for r in done) / n,
        "pf": (gp / gl) if gl > 0 else float("inf"),
        "dd": dd, "streak": best_streak, "total": sum(net),
    }


def _bt_row(label, st):
    if not st:
        return "  %-9s no trades" % label
    pc = lambda k: 100.0 * st["cls"].get(k, 0) / st["n"]
    ps = lambda k: 100.0 * st["stage_cls"].get(k, 0) / st["n"]
    return ("  %-9s n=%d | SL %.0f%% BE(s1) %.0f%% TSL/TP2s(s2) %.0f%% TP3(s3) %.0f%% | FLIP s0/s1/s2: %.0f%%/%.0f%%/%.0f%% "
            "| hit1:1(TP1) %.0f%% TP2 %.0f%% TP3 %.0f%% | wR s0/s1/s2/s3: %+.2f/%+.2f/%+.2f/%+.2f | win %.0f%% | avg %+.2fR "
            "(thirds %+.2fR, script %+.2fR) | PF %.2f | maxDD %.1fR | run %d" % (
                label, st["n"], pc("SL"), pc("BE"), pc("TP2s"), pc("TP3"),
                ps("FLIP_s0"), ps("FLIP_s1"), ps("FLIP_s2"),
                st["r1"], st["r2"], st["r3"],
                st["w_r"][0], st["w_r"][1], st["w_r"][2], st["w_r"][3],
                st["win"], st["avg"], st["avg_t"], st["avg_script"], min(st["pf"], 99.0), st["dd"], st["streak"]))


def bt_report(trades, counters, ncoins, fetch_summary=None):
    lines = [
        "BACKTEST 2-LAYER + STAGE/X/ENTRY REPORT | MEXC | %d coins | fee %.2f%% per side | LTF_CONFIRM=%s | chase %.2fR..%.2fR" % (
            ncoins, BT_FEE_PCT, "ON" if BT_LTF_CONFIRM else "OFF", BT_MIN_CHASE_R, BT_MAX_CHASE_R),
        "Stages: s0=pre-TP1 (SL/FLIP), s1=TP1 hit (BE/FLIP), s2=TP2 hit (TP2s trailing/FLIP), s3=TP3. wR = weighted R contribution.",
        ""
    ]
    for tf in BT_TFS:
        c = counters.get(tf, {})
        fs = (fetch_summary or {}).get(tf)
        t_rows = [r for r in trades if r[0] == tf]
        d_min = min((r[4] for r in t_rows), default=None)
        d_max = max((r[4] for r in t_rows), default=None)
        span = ""
        if d_min is not None and d_max is not None:
            s1 = datetime.fromtimestamp(d_min / 1000.0, tz=timezone.utc).strftime("%Y-%m-%d")
            s2 = datetime.fromtimestamp(d_max / 1000.0, tz=timezone.utc).strftime("%Y-%m-%d")
            span = " | %s to %s" % (s1, s2)
        lines.append("%s | signals sent %d (engine-level %d) | skipped: stale %d, opposite %d, ltf %d, invalid-risk %d, open %d%s" % (
            tf_label(tf), c.get("sent", 0), c.get("raw", 0), c.get("stale", 0),
            c.get("conflict", 0), c.get("ltf_filtered", 0), c.get("invalid_risk", 0), c.get("open", 0), span))
        if fs:
            lines.append("  data: %d coin jobs | %d closed candles fetched | %d coins below %d bars" % (
                fs["jobs"], fs["bars"], fs["short"], BT_MIN_BARS))
        for is_bot_flag, layer_lbl in [(0, "PINE"), (1, "BOT")]:
            for model, m_lbl in [("EN", "EN: entry = script EN"), ("ALERT", "ALERT: entry = alert close"), ("OPEN", "OPEN: entry = next candle open")]:
                lines.append(" %s %s" % (layer_lbl, m_lbl))
                for e_idx, e_name in enumerate(ENG_NAMES):
                    sub = [r for r in t_rows if r[12] == is_bot_flag and r[2] == e_idx]
                    lines.append(_bt_row(e_name, bt_stats(sub, model)))
                sub_all = [r for r in t_rows if r[12] == is_bot_flag and r[5] == 1]
                lines.append(_bt_row("ALL msgs", bt_stats(sub_all, model)))
        bot_all = [r for r in t_rows if r[12] == 1 and r[5] == 1 and r[14] != "OPEN" and r[28] != "OPEN"]
        if bot_all:
            diffs = sorted((r[24] - r[26]) - (r[31] - r[33]) for r in bot_all)
            m_d = sum(diffs) / len(diffs)
            med_d = diffs[len(diffs) // 2] if len(diffs) % 2 else (diffs[len(diffs) // 2 - 1] + diffs[len(diffs) // 2]) / 2.0
            lines.append(" X Delta (ALERT net R - OPEN net R, BOT ALL msgs): mean %+.3fR | median %+.3fR | n=%d" % (
                m_d, med_d, len(diffs)))
        chase_rows = [r for r in t_rows if r[12] == 1 and r[5] == 1 and r[21] != "OPEN"]
        if chase_rows:
            lines.append(" Chase buckets (ALL msgs, ALERT entry):")
            buckets = [
                ("behind EN (<0R)", lambda x: x < 0.0),
                ("0 - 0.25R", lambda x: 0.0 <= x < 0.25),
                ("0.25 - 0.5R", lambda x: 0.25 <= x < 0.5),
                ("0.5 - 1R", lambda x: 0.5 <= x < 1.0),
                ("above 1R", lambda x: x >= 1.0),
            ]
            for b_lbl, pred in buckets:
                b_sub = [r for r in chase_rows if pred(r[13])]
                if not b_sub:
                    continue
                net_b = [r[24] - r[26] for r in b_sub]
                gp = sum(x for x in net_b if x > 0)
                gl = -sum(x for x in net_b if x < 0)
                pf_b = (gp / gl) if gl > 0 else float("inf")
                lines.append("   %-15s n=%d | win %.0f%% | avg %+.2fR | PF %.2f" % (
                    b_lbl, len(b_sub), 100.0 * sum(1 for x in net_b if x > 0) / len(b_sub),
                    sum(net_b) / len(b_sub), min(pf_b, 99.0)))
        lines.append("")
    return "\n".join(lines).strip() + "\n"


def bt_write_csv(trades, path):
    head = ["tf", "coin", "engine", "side", "candle_open_utc", "is_message", "EN", "SL", "TP1", "TP2", "TP3", "alert_price", "is_bot", "moved_R"]
    for prefix in ("EN", "ALERT", "OPEN"):
        head += [f"{prefix}_class", f"{prefix}_stage", f"{prefix}_exit_utc", f"{prefix}_R", f"{prefix}_R_thirds", f"{prefix}_fee_R", f"{prefix}_R_script_order"]
    with open(path, "w", encoding="utf-8", newline="") as f:
        f.write(",".join(head) + "\n")
        for r in trades:
            out_r = list(r[:4]) + [datetime.fromtimestamp(r[4] / 1000.0, tz=timezone.utc).strftime("%Y-%m-%d %H:%M")] + list(r[5:14])
            for off in (14, 21, 28):
                out_r += [r[off], r[off + 1], datetime.fromtimestamp(r[off + 2] / 1000.0, tz=timezone.utc).strftime("%Y-%m-%d %H:%M"),
                          f"{r[off + 3]:.6f}", f"{r[off + 4]:.6f}", f"{r[off + 5]:.6f}", f"{r[off + 6]:.6f}"]
            f.write(",".join(str(x) for x in out_r) + "\n")


def run_backtest():
    invalid = [tf for tf in BT_TFS if tf not in BT_CAPS]
    if invalid:
        raise SystemExit("Unsupported BT_TFS: %s" % ", ".join(invalid))
    if DATA_SOURCE != "mexc":
        print("ERROR: backtest needs DATA_SOURCE=mexc")
        sys.exit(1)
    now_ts = time.time()
    syms = get_symbols()
    if not syms:
        print("ERROR: no symbols from MEXC")
        sys.exit(1)
    vols = {}
    try:
        _, vols = mexc_symbols_and_vol()
    except Exception:
        pass
    if SYMBOLS_ENV:
        coins = syms
    elif vols:
        coins = sorted(syms, key=lambda x: -vols.get(x, 0.0))
    else:
        coins = syms
    if BT_COINS > 0:
        coins = coins[:BT_COINS]
    print("Backtesting %d coins across [%s] (fee=%.2f%%, LTF_CONFIRM=%s)..." % (
        len(coins), ",".join(BT_TFS), BT_FEE_PCT, BT_LTF_CONFIRM))

    hist_by_sym = {s: {} for s in coins}
    htf_by_sym = {s: {} for s in coins}
    sub_by_sym = {s: {} for s in coins}
    fetch_summary = {tf: {"jobs": 0, "bars": 0, "short": 0} for tf in BT_TFS}
    needed_subs = sorted({s for tf in BT_TFS for s in LTF_MOM_MAP.get(tf, ())}) if BT_LTF_CONFIRM else []

    def _fetch_one(sym):
        hm = {}
        htm = {}
        f_stats = {}
        for tf in BT_TFS:
            rows = bt_fetch_hist(sym, tf, BT_CAPS[tf], now_ts)
            hm[tf] = rows
            f_stats[tf] = len(rows)
            htf_tf = None
            for cand_tf, cand_min in sorted(TF_MIN.items(), key=lambda x: x[1]):
                if cand_min == tf_to_htf_minutes(TF_MIN[tf]) and cand_tf in MEXC_INT:
                    htf_tf = cand_tf
                    break
            htm[tf] = bt_fetch_hist(sym, htf_tf, min(BT_CAPS.get(tf, 365) * 2, 3650), now_ts) if htf_tf else []
        sm = {}
        if BT_LTF_CONFIRM and needed_subs:
            max_days = max(BT_CAPS.get(tf, 365) for tf in BT_TFS)
            start_s = int(now_ts) - int(max_days * 86400)
            for stf in needed_subs:
                sm[stf] = _fetch_sub_klines(sym, stf, start_s, int(now_ts))
        return sym, hm, htm, sm, f_stats

    with ThreadPoolExecutor(max_workers=MAX_WORKERS) as ex:
        for sym, hm, htm, sm, f_stats in ex.map(_fetch_one, coins):
            hist_by_sym[sym] = hm
            htf_by_sym[sym] = htm
            sub_by_sym[sym] = sm
            for tf in BT_TFS:
                cnt_b = f_stats.get(tf, 0)
                fetch_summary[tf]["jobs"] += 1
                fetch_summary[tf]["bars"] += cnt_b
                if cnt_b < BT_MIN_BARS:
                    fetch_summary[tf]["short"] += 1

    tasks = []
    for sym in coins:
        name = sym.replace("_USDT", "")
        for tf in BT_TFS:
            rows = hist_by_sym[sym].get(tf, [])
            if len(rows) >= BT_MIN_BARS:
                tasks.append((sym, name, tf, rows, htf_by_sym[sym].get(tf, []), sub_by_sym[sym]))

    all_trades = []
    counters = {tf: {"raw": 0, "stale": 0, "conflict": 0, "sent": 0, "open": 0, "invalid_risk": 0, "ltf_filtered": 0} for tf in BT_TFS}
    with ThreadPoolExecutor(max_workers=MAX_WORKERS) as ex:
        for t_part, c_part in ex.map(bt_compute, tasks):
            all_trades.extend(t_part)
            for row in t_part:
                if row[12] == 1 and row[5] == 1:
                    counters[row[0]]["sent"] += 1
            for tf in BT_TFS:
                pass
        # aggregate per-tf event counters cleanly
    for sym in coins:
        name = sym.replace("_USDT", "")
        for tf in BT_TFS:
            rows = hist_by_sym[sym].get(tf, [])
            if len(rows) < BT_MIN_BARS:
                continue
            _, c_part = bt_compute((sym, name, tf, rows, htf_by_sym[sym].get(tf, []), sub_by_sym[sym]))
            for k, v in c_part.items():
                if k != "sent":
                    counters[tf][k] += v

    for tf in BT_TFS:
        fs = fetch_summary[tf]
        print("  %s: %d coin jobs | %d closed candles fetched | %d coins below %d bars" % (
            tf_label(tf), fs["jobs"], fs["bars"], fs["short"], BT_MIN_BARS))

    os.makedirs(BT_OUT_DIR, exist_ok=True)
    rep_txt = bt_report(all_trades, counters, len(coins), fetch_summary=fetch_summary)
    rep_path = os.path.join(BT_OUT_DIR, "bt_report.txt")
    csv_path = os.path.join(BT_OUT_DIR, "bt_trades.csv")
    with open(rep_path, "w", encoding="utf-8") as f:
        f.write(rep_txt)
    bt_write_csv(all_trades, csv_path)
    print("Saved:", rep_path, "and", csv_path)
    if TELEGRAM_TOKEN and TELEGRAM_CHAT_ID:
        summary_lines = [ln for ln in rep_txt.splitlines() if ln and not ln.startswith("  ")]
        tg_only("Backtest Complete:\n" + "\n".join(summary_lines[:24]))


# ============================================================
# CLI ENTRYPOINT
# ============================================================
if __name__ == "__main__":
    a = sys.argv[1:]
    if a and a[0] == "--test-telegram":
        m = "✅ Test message from JK Signal Bot"
        r1 = tg_only(m) if TELEGRAM_TOKEN and TELEGRAM_CHAT_ID else False
        r2 = ntfy_send(m)
        print("Telegram:", "OK" if r1 else "FAILED (token / chat id missing or wrong)")
        print("ntfy    :", "OK" if r2 else ("FAILED" if NTFY_TOPIC else "disabled"))
        if not (r1 or r2):
            sys.exit(1)
    elif a and a[0] == "--get-chat-id":
        get_chat_id()
    elif a and a[0] == "--list-symbols":
        list_symbols()
    elif a and a[0] == "--study":
        run_study()
    elif a and a[0] == "--backtest":
        run_backtest()
    elif a and a[0] == "--check" and len(a) >= 3:
        check(a[1].upper(), a[2].lower())
    elif a and a[0] == "--once":
        run_forever(once=True)
    else:
        start_health_server()
        run_forever()
