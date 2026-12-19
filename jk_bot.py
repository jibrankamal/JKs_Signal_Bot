#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
JK's Signal Engine - Python port + Telegram alerts (GitHub Actions / Termux / PC)

- Scans all crypto USDT perpetual futures on MEXC (WEEX / Binance selectable), new listings included
- Same logic as the Pine script: Sniper + Elite + Momentum engines, ATR instance (1H / 4H),
  Instance 2 = 20% SL (1D), Instance 3 = 25% SL (1W), Every-Signal fast slot, Flip slot
- On every candle close, sends a Telegram message for each FRESH LONG / SHORT signal
  (signals whose TP1 / TP2 were already hit on the signal candle are skipped)
- Tells you whether the coin is also listed on WEEX (and converts 1000x prices to the WEEX unit)

Usage:
    python jk_bot.py --once             -> one scan of the candles that just closed (used by GitHub Actions)
    python jk_bot.py                    -> run forever (PC / Termux)
    python jk_bot.py --test-telegram    -> send a test message
    python jk_bot.py --check BTCUSDT 1h -> print the last signals of one coin (compare with TradingView)
    python jk_bot.py --list-symbols     -> show which contracts are scanned / skipped as non-crypto
    python jk_bot.py --study            -> research: replay the last days at 5-minute steps (live candle behaviour)
    python jk_bot.py --backtest         -> research: 2-Layer - Pine Mode + Bot Mode + X
    python jk_bot.py --get-chat-id      -> print YOUR Telegram chat id (press START on your bot first)
"""
import json
import math
import os
import sys
import threading
import time
from bisect import bisect_left, bisect_right
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta, timezone
from http.server import BaseHTTPRequestHandler, HTTPServer

import requests

# ============================================================
# CONFIG  (edit this part only)
# ============================================================
# Secrets come from ENVIRONMENT VARIABLES only (never write them in this file / GitHub):
#   TELEGRAM_TOKEN, CHAT_ID  (and optionally NTFY_TOPIC)
TELEGRAM_TOKEN = os.environ.get("TELEGRAM_TOKEN", "")
TELEGRAM_CHAT_ID = os.environ.get("CHAT_ID", "")
# Backup push channel (free "ntfy" app). Topic name = password. Leave empty to disable.
NTFY_TOPIC = os.environ.get("NTFY_TOPIC", "")

# DATA_SOURCE: "mexc"    = MEXC Futures candles (default; volume matches your TradingView MEXC chart)
#              "weex"    = WEEX Futures candles (API v3)
#              "binance" = Binance Futures candles (blocked on US servers such as GitHub)
DATA_SOURCE = os.environ.get("DATA_SOURCE", "mexc").lower()
# If the main source is blocked on the server (HTTP 403/451) the bot switches to this one and tells you on Telegram.
FALLBACK_SOURCE = os.environ.get("FALLBACK_SOURCE", "weex").lower()
TIMEFRAMES = ["1h", "2h", "4h", "1d", "1w"]   # supported: 1h 2h 4h 1d 1w
ONLY_WEEX = False              # True = only coins that are also listed on WEEX Futures (you trade on WEEX)
MIN_24H_VOLUME_USDT = 1_000_000  # skip illiquid coins (24h turnover in USDT). 0 = no filter
ONLY_CRYPTO = True             # True = crypto perpetuals only (no stock / forex / gold / metal / index contracts)
EXCLUDE = []                   # extra symbols to skip, e.g. ["USDCUSDT"]
STOCKLIKE_CHECK = True         # skip contracts whose candles go flat in off-market hours (stock-like)
STOCKLIKE_FLAT_RATIO = 0.12    # >= 12% flat candles in the last ~7 days = stock-like

# Non-crypto filter (MEXC). A contract is skipped if its base coin is in this list, or its sector tag / index source says so.
NON_CRYPTO_BASES = set("""XAU XAG XPT XPD XCU GOLD SILVER PLATINUM PALLADIUM COPPER OIL USOIL UKOIL BRENT WTI NATGAS NGAS CL BZ
XAUT PAXG EUR GBP JPY AUD CAD CHF NZD CNH CNY MXN TRY BRL INR KRW SGD HKD DXY US30 US100 US500 NAS100 SPX SPX500 NDX DJI
DAX GER40 UK100 JP225 HK50 VIX AAPL MSFT NVDA TSLA AMZN GOOGL GOOG META NFLX AMD INTC AVGO ORCL ADBE CRM CSCO QCOM TXN MU
ASML TSM TSMC BABA PDD JD BIDU NIO PLTR SNOW UBER ABNB SHOP PYPL HOOD COIN MSTR CRCL GME AMC DIS NKE KO PEP MCD WMT COST HD
JPM BAC GS MS XOM CVX CVS UNH JNJ PFE LLY MRK ABBV BKNG INTU AXP MUFG LENOVO SOFTBANK HITACHI MITSUBISHI MURATA RENESAS SOXL
SPY QQQ IWM GLD SLV USO TLT HYG""".split())
NON_CRYPTO_TAG_WORDS = ("stock", "tradfi", "forex", "metal", "commodit", "equity", "etf")
CRYPTO_EXCHANGES = ("BINANCE", "BYBIT", "BITGET", "OKX", "HTX", "KUCOIN", "GATE", "MEXC", "COINBASE", "KRAKEN",
                    "BITFINEX", "UPBIT", "BITHUMB", "HUOBI", "BITSTAMP", "CRYPTO")

# Alerts per engine (same as the Pine 'Alerts' group)
ALERT_SNIPER = True
ALERT_ELITE = True
ALERT_MOMENTUM = True
ALERT_SLOT_C = True            # also alert when only the Fast WVAD slot opens the trade
SHOW_LEVELS = True             # Entry / SL / TPs inside the message
SHOW_ENGINE = False            # True = add a line with the engine name(s) that fired (e.g. "Engine: Elite, Sniper (Fast)")
BLOCK_OPPOSITE_SAME_TF = True  # same coin + same timeframe + same candle with LONG and SHORT = ignore both (1H long + 4H short is fine)
MAX_SIGNALS = 0               # 0 = send every signal. >0 = send only the best N per scan, rest as a short list
SKIP_STALE = True              # skip signals where TP1 / TP2 was already hit on the signal candle (or SL already hit)

# Signal logic (defaults = your Pine script defaults)
USE_SEC = True                 # "Every Signal Slot" (Slot C)
USE_SLOT_D = True              # "Flip Signal Slot"
ENGINE_ON = [True, True, True]             # Sniper, Elite, Momentum
USE_HTF = [True, False, True]              # HTF Alignment per engine
USE_VOL = [True, True, True]               # Volume confirmation per engine
USE_CC = [True, False, False]              # Candle confirmation per engine
SNIPER_USE_EMA200 = True
USE_GATE = [True, True, True]              # WVAD + HTF Open Gate
USE_INV = [True, True, True]               # WVAD + HTF Invalidation (used only when USE_SLOT_D = False)
HTF_MINUTES = 240
VOL_LEN = 20
ATR_LEN = 14
RR = (1.0, 2.0, 3.0)

# Instances per timeframe (your Pine settings):
#   "atr": True  -> ATR instance (auto SL by timeframe) + Every-Signal fast slot (Slot C)
#   "inst": {2: 20.0} -> Instance 2 with a fixed 20% SL ; {3: 25.0} -> Instance 3 with a fixed 25% SL
TF_PROFILES = {
    "default": {"atr": True, "inst": {}},          # 15m / 30m / 1h / 4h : ATR instance
    "1d": {"atr": False, "inst": {2: 20.0}},       # 1D : Instance 2, SL 20%
    "1w": {"atr": False, "inst": {3: 25.0}},       # 1W : Instance 3, SL 25%
}
WARM_BARS = 60                 # first bars skipped before the trade simulation starts
MIN_BARS = 100                 # coins with fewer closed candles are skipped

# Data / system
LTF_LIMIT = 1000               # candles fetched per coin (1000 = weight 5, 499 = weight 2)
WORKERS = 4
DELAY_AFTER_CLOSE = 6          # seconds to wait after candle close before scanning
BASE = os.environ.get("BINANCE_BASE", "https://fapi.binance.com")
WEEX_BASE = "https://api-contract.weex.com"
MEXC_BASES = ["https://contract.mexc.com", "https://api.mexc.com", "https://futures.mexc.com"]
MEXC_REAL = os.environ.get("MEXC_REAL", "0") == "1"   # 1 = use MEXC realOpen/realHigh/... instead of the normal candle fields
ONCE_WINDOW = int(os.environ.get("ONCE_WINDOW", "1800"))   # --once: only scan candles that closed within this many seconds
ENTRY_FIX = os.environ.get("ENTRY_FIX", "0") == "1"   # 1 = live scan anchors entry/ATR/SL/TP on the signal candle close (backtest compares both models)
FORCE_RESCAN = os.environ.get("FORCE_RESCAN", "0") == "1"      # manual test run: ignore "already sent / already scanned" memory
SCAN_SUMMARY = os.environ.get("SCAN_SUMMARY", "0") == "1"  # send "scan finished" message even when 0 signals
STATE_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "jk_state.json")
# ============================================================

NAN = float("nan")
TF_MIN = {"1m": 1, "3m": 3, "5m": 5, "15m": 15, "30m": 30, "1h": 60, "2h": 120, "4h": 240, "1d": 1440, "1w": 10080}
MEXC_INT = {"5m": "Min5", "15m": "Min15", "30m": "Min30", "1h": "Min60", "4h": "Hour4", "8h": "Hour8", "1d": "Day1", "1w": "Week1"}
ENG_NAMES = ["Sniper", "Elite", "Momentum"]
ENG_ALERT = [ALERT_SNIPER, ALERT_ELITE, ALERT_MOMENTUM]
PKT = timezone(timedelta(hours=5))

SESSION = requests.Session()
USED_W = 0
LAST_ERR = [""]          # last HTTP problem (shown in logs / Telegram)
PROBLEM = [False]        # becomes True if something went wrong -> run turns red
LOADED = [0]             # how many coins returned candles in this scan
FRESH = [0]              # how many of them have a freshly closed candle
STALE = [0]              # signals skipped because TP1/TP2 was already hit
CONFLICT = [0]           # coins skipped because LONG and SHORT fired together on the same timeframe
EXCLUDED = []            # (symbol, reason) skipped as non-crypto
FLATX = []               # symbols skipped as stock-like (flat off-hours candles)
VOL_PREFILTER = [False]  # True when the ticker volume pre-filter was applied


# ------------------------------------------------------------
# Indicators (Pine-compatible, NaN aware)
# ------------------------------------------------------------
def sma(x, n):
    L = len(x)
    out = [NAN] * L
    s = 0.0
    bad = 0
    for i in range(L):
        v = x[i]
        if v != v:
            bad += 1
        else:
            s += v
        if i >= n:
            u = x[i - n]
            if u != u:
                bad -= 1
            else:
                s -= u
        if i >= n - 1 and bad == 0:
            out[i] = s / n
    return out


def ema(x, n):
    L = len(x)
    out = [NAN] * L
    if L < n:
        return out
    a = 2.0 / (n + 1)
    prev = sum(x[:n]) / n
    out[n - 1] = prev
    for i in range(n, L):
        prev = a * x[i] + (1 - a) * prev
        out[i] = prev
    return out


def atr_rma(h, l, c, n):
    L = len(c)
    tr = [h[0] - l[0]] + [max(h[i] - l[i], abs(h[i] - c[i - 1]), abs(l[i] - c[i - 1])) for i in range(1, L)]
    out = [NAN] * L
    if L < n:
        return out
    prev = sum(tr[:n]) / n
    out[n - 1] = prev
    for i in range(n, L):
        prev = (prev * (n - 1) + tr[i]) / n
        out[i] = prev
    return out


def highest(x, n):
    return [max(x[i - n + 1:i + 1]) if i >= n - 1 else NAN for i in range(len(x))]


def lowest(x, n):
    return [min(x[i - n + 1:i + 1]) if i >= n - 1 else NAN for i in range(len(x))]


def atr_params(tfmin):
    t = tfmin
    mult = 1.4 if t <= 1 else 1.6 if t <= 5 else 2.0 if t <= 15 else 2.25 if t <= 30 else 2.5 if t <= 60 else 3.75 if t <= 120 else 6.0 if t <= 240 else 3.5
    mn = 0.4 if t <= 1 else 0.5 if t <= 5 else 0.5 if t <= 15 else 0.75 if t <= 30 else 1.0 if t <= 60 else 2.75 if t <= 120 else 4.5 if t <= 240 else 6.0
    mx = 3.0 if t <= 1 else 3.5 if t <= 5 else 4.0 if t <= 15 else 5.0 if t <= 30 else 6.0 if t <= 60 else 7.5 if t <= 120 else 8.0 if t <= 240 else 10.0
    return mult, mn, mx


# ------------------------------------------------------------
# HTF data (4H) -> arrays aligned to the lower timeframe
# ------------------------------------------------------------
def build_htf(klines):
    t = [int(k[0]) for k in klines]
    o = [float(k[1]) for k in klines]
    c = [float(k[4]) for k in klines]
    v = [float(k[5]) for k in klines]
    e = ema(c, 200)
    a = sma(v, VOL_LEN)
    keep = 400
    return {"t": t[-keep:], "o": o[-keep:], "c": c[-keep:], "v": v[-keep:], "ema": e[-keep:], "avg": a[-keep:]}


def align_htf(t, tf_ms, H):
    """lookahead_off values (last COMPLETED HTF bar as of LTF close) + momentum prev-bar colour (lookahead_on, [1])."""
    n = len(t)
    htf_ms = HTF_MINUTES * 60000
    hclose = [x + htf_ms for x in H["t"]]
    hEma, hVol, hAvg = [NAN] * n, [NAN] * n, [NAN] * n
    hBull, hBear = [False] * n, [False] * n
    for i in range(n):
        j = bisect_right(hclose, t[i] + tf_ms) - 1
        if j >= 0:
            hEma[i], hVol[i], hAvg[i] = H["ema"][j], H["v"][j], H["avg"][j]
        if tf_ms > htf_ms:
            p = j - 1                                    # chart TF above HTF: [1] of the last HTF bar inside the chart bar
        else:
            p = bisect_right(H["t"], t[i]) - 2           # HTF bar containing this candle, minus one
        if p >= 0:
            hBull[i] = H["c"][p] > H["o"][p]
            hBear[i] = H["c"][p] < H["o"][p]
    return hEma, hVol, hAvg, hBull, hBear


# ------------------------------------------------------------
# Signal engines (port of the Pine script)
# ------------------------------------------------------------
def compute_engines(D, tfmin):
    o, h, l, c, v = D["o"], D["h"], D["l"], D["c"], D["v"]
    n = len(c)
    hEma, hVol, hAvg, hBull, hBear = D["hEma"], D["hVol"], D["hAvg"], D["hBull"], D["hBear"]

    # WVAD
    raw = [((c[i] - o[i]) / (h[i] - l[i]) * v[i]) if h[i] != l[i] else 0.0 for i in range(n)]
    sumSlow = [x * 20 for x in sma(raw, 20)]
    finSlow = sma(sumSlow, 9)
    sigSlow = sma(finSlow, 9)
    sumFast = [x * 10 for x in sma(raw, 10)]
    finFast = sma(sumFast, 5)
    sigFast = sma(finFast, 5)
    wvBull, wvBear, wvFBull, wvFBear = [False] * n, [False] * n, [False] * n, [False] * n
    for i in range(n):
        diff = finFast[i] - sigFast[i]
        cap = abs(finSlow[i]) * 0.20 + 0.000001
        bullFS = finFast[i] > sigFast[i] and diff > cap
        bearFS = finFast[i] < sigFast[i] and diff < -cap
        bullSlow = finSlow[i] > sigSlow[i]
        bearSlow = finSlow[i] < sigSlow[i]
        wvBull[i] = bullSlow and not bearFS
        wvBear[i] = bearSlow and not bullFS
        wvFBull[i] = finFast[i] > sigFast[i]
        wvFBear[i] = finFast[i] < sigFast[i]

    ema200 = ema(c, 200)
    curAvgVol = sma(v, VOL_LEN)

    def vol_ok(e, i):
        if not USE_VOL[e]:
            return True
        if USE_HTF[e]:
            return hVol[i] > hAvg[i]
        return v[i] > curAvgVol[i]

    # ---- Sniper
    is_scalp = tfmin <= 5
    dmult = 1.2 if is_scalp else 0.6
    win = 10 if is_scalp else 7
    sHi, sLo = highest(h, win), lowest(l, win)
    rng = [h[i] - l[i] for i in range(n)]
    rngS = sma(rng, 20)
    # ---- Elite
    eHi, eLo = highest(h, 10), lowest(l, 10)

    def pend_logic(rawL, rawS, use_cc):
        if not use_cc:
            return rawL, rawS
        outL, outS = [False] * n, [False] * n
        pL = pS = False
        for i in range(n):
            pLp, pSp = pL, pS
            if rawL[i] and not pL:
                pL = True
            if rawS[i] and not pS:
                pS = True
            if pL and c[i] < o[i]:
                pL = False
            if pS and c[i] > o[i]:
                pS = False
            outL[i] = pLp and not pL
            outS[i] = pSp and not pS
        return outL, outS

    # Sniper raw
    sRawL, sRawS = [False] * n, [False] * n
    for i in range(2, n):
        disp = rng[i] > rngS[i] * dmult
        coreL = l[i - 1] <= sLo[i - 2] and c[i] > sLo[i - 2] and c[i] > o[i] and disp
        coreS = h[i - 1] >= sHi[i - 2] and c[i] < sHi[i - 2] and c[i] < o[i] and disp
        vo = vol_ok(0, i)
        sRawL[i] = coreL and (not USE_HTF[0] or c[i] > hEma[i]) and vo
        sRawS[i] = coreS and (not USE_HTF[0] or c[i] < hEma[i]) and vo
    sL, sS = pend_logic(sRawL, sRawS, USE_CC[0])
    if SNIPER_USE_EMA200:
        sL = [sL[i] and c[i] > ema200[i] for i in range(n)]
        sS = [sS[i] and c[i] < ema200[i] for i in range(n)]

    # Elite raw
    eRawL, eRawS = [False] * n, [False] * n
    for i in range(2, n):
        coreL = l[i - 1] <= eLo[i - 2] and c[i] > eLo[i - 2] and c[i] > o[i]
        coreS = h[i - 1] >= eHi[i - 2] and c[i] < eHi[i - 2] and c[i] < o[i]
        vo = vol_ok(1, i)
        eRawL[i] = coreL and (not USE_HTF[1] or c[i] > hEma[i]) and vo
        eRawS[i] = coreS and (not USE_HTF[1] or c[i] < hEma[i]) and vo
    eL, eS = pend_logic(eRawL, eRawS, USE_CC[1])

    # Momentum
    wsum = [x * 30 for x in sma(raw, 30)]
    fin = sma(wsum, 9)
    sig = sma(fin, 15)
    mRawL, mRawS = [False] * n, [False] * n
    for i in range(2, n):
        f1, s1, f2, s2 = fin[i - 1], sig[i - 1], fin[i - 2], sig[i - 2]
        xo = f1 > s1 and f2 <= s2
        xu = f1 < s1 and f2 >= s2
        vo = vol_ok(2, i)
        mRawL[i] = xo and (not USE_HTF[2] or hBull[i]) and vo
        mRawS[i] = xu and (not USE_HTF[2] or hBear[i]) and vo
    mL, mS = pend_logic(mRawL, mRawS, USE_CC[2])

    wBull = [fin[i] > sig[i] for i in range(n)]
    wBear = [fin[i] < sig[i] for i in range(n)]

    engL = [sL, eL, mL]
    engS = [sS, eS, mS]
    invBull = [[wvBull[i] and c[i] > hEma[i] for i in range(n)]] * 2 + [[wBull[i] and hBull[i] for i in range(n)]]
    invBear = [[wvBear[i] and c[i] < hEma[i] for i in range(n)]] * 2 + [[wBear[i] and hBear[i] for i in range(n)]]
    fBull = [[wvFBull[i] and c[i] > hEma[i] for i in range(n)]] * 2 + [wBull]
    fBear = [[wvFBear[i] and c[i] < hEma[i] for i in range(n)]] * 2 + [wBear]
    return engL, engS, invBull, invBear, fBull, fBear


class Trd:
    __slots__ = ("act", "hit1", "hit2", "ep", "sl", "t1", "t2", "t3", "bi")

    def __init__(self):
        self.act = False
        self.hit1 = self.hit2 = False
        self.ep = self.sl = self.t1 = self.t2 = self.t3 = NAN
        self.bi = -1


def open_trade(t, is_short, ep0, atr0, bi, mult, mn, mx, fixed_pct=None):
    # Bad/zero-price candles must never reach percentage/ATR calculations.
    if not math.isfinite(ep0) or ep0 <= 0:
        return
    if fixed_pct is not None:
        sl_pct = fixed_pct
    else:
        sl_pct = min(max(atr0 * mult / ep0 * 100.0, mn), mx)
    up, dn = 1 + sl_pct / 100.0, 1 - sl_pct / 100.0
    k = dn if is_short else up
    t.act, t.hit1, t.hit2 = True, False, False
    t.ep, t.bi = ep0, bi
    t.sl = ep0 * (up if is_short else dn)
    t.t1 = ep0 * k ** RR[0]
    t.t2 = ep0 * k ** RR[1]
    t.t3 = ep0 * k ** RR[2]


def track(t, is_short, hi, lo):
    if not t.act:
        return
    h1 = lo <= t.t1 if is_short else hi >= t.t1
    if h1 and not t.hit1:
        t.hit1 = True
        t.sl = t.ep
    h2 = lo <= t.t2 if is_short else hi >= t.t2
    if h2 and not t.hit2:
        t.hit2 = True
        t.sl = t.t1
    done = (hi >= t.sl or lo <= t.t3) if is_short else (lo <= t.sl or hi >= t.t3)
    if done:
        t.act = False


def runners_for(tf):
    """-> list of (runner_id, fixed_sl_pct or None). 0 = ATR instance, 1-3 = Instance 1/2/3, 4 = fast Slot C."""
    prof = TF_PROFILES.get(tf) or TF_PROFILES["default"]
    rs = []
    if prof.get("atr", True):
        rs.append((0, None))
    for k in sorted(prof.get("inst", {})):
        rs.append((k, float(prof["inst"][k])))
    if prof.get("atr", True) and USE_SEC:
        rs.append((4, None))
    return rs


def simulate(D, tfmin, tf=None, sim_bars=3000, entry_fix=None):
    """Returns events: (bar_index, engine, runner, 'LONG'/'SHORT', ep, sl, t1, t2, t3, tp_already_hit, still_active, fixed_sl_pct)"""
    if entry_fix is None:
        entry_fix = ENTRY_FIX
    n = len(D["c"])
    engL, engS, invBull, invBear, fBull, fBear = compute_engines(D, tfmin)
    atr = atr_rma(D["h"], D["l"], D["c"], ATR_LEN)
    mult, mn, mx = atr_params(tfmin)
    c, h, l = D["c"], D["h"], D["l"]
    runners = runners_for(tf)
    start = max(WARM_BARS, n - sim_bars)
    trades = {(e, r, s): Trd() for e in range(3) for r, _ in runners for s in (0, 1)}
    events = []
    for i in range(start, n):
        ep0, atr0 = (c[i], atr[i]) if entry_fix else (c[i - 1], atr[i - 1])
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
                    if lT and B.act:
                        B.act = False
                elif USE_INV[e]:
                    if sT and A.act and iBear:
                        A.act = False
                    if lT and B.act and iBull:
                        B.act = False
                opL = opS = False
                if not A.act and lT and (not B.act or not USE_GATE[e] or iBull):
                    open_trade(A, False, ep0, atr0, i, mult, mn, mx, fixed)
                    opL = True
                if not B.act and sT and (not A.act or not USE_GATE[e] or iBear):
                    open_trade(B, True, ep0, atr0, i, mult, mn, mx, fixed)
                    opS = True
                if not (entry_fix and opL):      # fixed entry = signal candle close: that candle can never hit TP/SL
                    track(A, False, h[i], l[i])
                if not (entry_fix and opS):
                    track(B, True, h[i], l[i])
                if opL:
                    events.append((i, e, r, "LONG", A.ep, A.sl, A.t1, A.t2, A.t3, A.hit1 or A.hit2, A.act, fixed))
                if opS:
                    events.append((i, e, r, "SHORT", B.ep, B.sl, B.t1, B.t2, B.t3, B.hit1 or B.hit2, B.act, fixed))
    return events


def dedupe_last_bar(events, last_i):
    """Signals of the last closed candle: one line per engine + side (main slot first), stale ones skipped."""
    seen, out = set(), []
    for ev in events:
        i, e, r, side = ev[0], ev[1], ev[2], ev[3]
        if i != last_i or not ENG_ALERT[e] or (r == 4 and not ALERT_SLOT_C):
            continue
        if SKIP_STALE and (ev[9] or not ev[10]):
            STALE[0] += 1
            continue
        if (e, side) in seen:
            continue
        seen.add((e, side))
        out.append(ev)
    return out


def runner_tag(ev):
    tag = ENG_NAMES[ev[1]]
    if ev[2] == 4:
        tag += " (Fast)"
    elif ev[2] in (1, 2, 3):
        tag += " (Inst %d, %g%% SL)" % (ev[2], ev[11])
    return tag


# ------------------------------------------------------------
# Binance / WEEX data
# ------------------------------------------------------------
def api_get(path, params=None):
    global USED_W
    for attempt in range(5):
        if USED_W > 1800:
            time.sleep(12)
            USED_W = 0
        try:
            r = SESSION.get(BASE + path, params=params, timeout=20)
        except requests.RequestException:
            time.sleep(2 * (attempt + 1))
            continue
        w = r.headers.get("x-mbx-used-weight-1m")
        if w and w.isdigit():
            USED_W = int(w)
        if r.status_code == 200:
            return r.json()
        if r.status_code in (429, 418):
            time.sleep(int(r.headers.get("Retry-After", "30")))
            continue
        LAST_ERR[0] = "Binance HTTP %d: %s" % (r.status_code, r.text[:150].replace("\n", " "))
        if r.status_code in (451, 403):
            raise RuntimeError("Binance API blocked from this network/server (HTTP %d)" % r.status_code)
        time.sleep(2)
    return None


_WLOCK = threading.Lock()
_WLAST = [0.0]


def weex_get(path, params=None):
    for attempt in range(5):
        with _WLOCK:                                   # ~8 requests / second, shared by all threads
            wait = _WLAST[0] + 0.12 - time.time()
            if wait > 0:
                time.sleep(wait)
            _WLAST[0] = time.time()
        try:
            r = SESSION.get(WEEX_BASE + path, params=params, timeout=20, headers={"User-Agent": "Mozilla/5.0"})
        except requests.RequestException:
            time.sleep(2 * (attempt + 1))
            continue
        if r.status_code == 200:
            try:
                return r.json()
            except ValueError:
                LAST_ERR[0] = "WEEX answered 200 but not JSON: %s" % r.text[:150].replace("\n", " ")
                time.sleep(2)
                continue
        LAST_ERR[0] = "WEEX HTTP %d on %s: %s" % (r.status_code, path, r.text[:150].replace("\n", " "))
        if r.status_code == 429:
            time.sleep(5 * (attempt + 1))
            continue
        if r.status_code in (451, 403):
            raise RuntimeError("WEEX API blocked from this network/server (HTTP %d)" % r.status_code)
        time.sleep(2)
    return None


_MLOCK = threading.Lock()
_MLAST = [0.0]


def mexc_get(path, params=None):
    """MEXC futures public API. Try alternate public hosts before reporting a network block."""
    blocked_status = None
    for base in MEXC_BASES:
        for attempt in range(3):
            with _MLOCK:
                wait = _MLAST[0] + 0.14 - time.time()
                if wait > 0:
                    time.sleep(wait)
                _MLAST[0] = time.time()
            try:
                r = SESSION.get(base + path, params=params, timeout=20, headers={"User-Agent": "Mozilla/5.0"})
            except requests.RequestException as ex:
                LAST_ERR[0] = "MEXC network error: %s" % str(ex)[:120]
                time.sleep(2 * (attempt + 1))
                continue
            if r.status_code == 200:
                try:
                    js = r.json()
                except ValueError:
                    LAST_ERR[0] = "MEXC answered 200 but not JSON: %s" % r.text[:120].replace("\n", " ")
                    time.sleep(2)
                    continue
                if isinstance(js, dict) and js.get("success") is False:
                    msg = str(js.get("message") or js.get("msg") or "")
                    LAST_ERR[0] = "MEXC code %s: %s" % (js.get("code"), msg[:120])
                    if "frequen" in msg.lower() or "limit" in msg.lower() or js.get("code") in (429, 510):
                        time.sleep(3 * (attempt + 1))
                        continue
                    return None
                return js
            LAST_ERR[0] = "MEXC HTTP %d on %s via %s: %s" % (r.status_code, path, base, r.text[:120].replace("\n", " "))
            if r.status_code == 429:
                time.sleep(5 * (attempt + 1))
                continue
            if r.status_code in (403, 451):
                blocked_status = r.status_code
                break
            if r.status_code in (400, 404):
                break
            time.sleep(2)
    if blocked_status:
        raise RuntimeError("MEXC API blocked from this network/server (HTTP %d) on available public hosts" % blocked_status)
    return None

def mexc_crypto_check(x):
    base = str(x.get("baseCoin", "")).upper()
    if base in NON_CRYPTO_BASES:
        return False, "blocklist"
    if x.get("typeLabel") in (1, 2):
        return False, "tradfi/stock label"
    tags = " ".join(str(t).lower() for t in (x.get("conceptPlate") or []))
    for w in NON_CRYPTO_TAG_WORDS:
        if w in tags:
            return False, "sector tag '%s'" % w
    io = [str(z).upper() for z in (x.get("indexOrigin") or [])]
    if io and not any(any(ex in z for ex in CRYPTO_EXCHANGES) for z in io):
        return False, "index source " + ",".join(io)[:30]
    return True, ""


def get_symbols_mexc():
    EXCLUDED[:] = []
    data = mexc_get("/api/v1/contract/detail")
    rows = data.get("data") if isinstance(data, dict) else None
    if not rows:
        data = mexc_get("/api/v1/contract/detail/country")
        rows = data.get("data") if isinstance(data, dict) else None
    if isinstance(rows, dict):
        rows = [rows]
    if not rows:
        if not LAST_ERR[0]:
            LAST_ERR[0] = "MEXC contract list is empty: %s" % str(data)[:150]
        return {}
    out = {}
    for x in rows:
        sym = str(x.get("symbol", ""))
        if not sym.endswith("_USDT"):
            continue
        if x.get("futureType") not in (None, 1) or x.get("state") not in (None, 0):
            continue
        if x.get("type") not in (None, 1) or x.get("isHidden"):
            continue
        if str(x.get("settleCoin") or "USDT").upper() != "USDT":
            continue
        name = sym.replace("_", "")
        if name in EXCLUDE:
            continue
        if ONLY_CRYPTO:
            ok, why = mexc_crypto_check(x)
            if not ok:
                EXCLUDED.append((name, why))
                continue
        ps = x.get("priceScale")
        out[sym] = {"base": str(x.get("baseCoin") or sym[:-5]).upper(), "name": name,
                    "dec": int(ps) if isinstance(ps, (int, float)) else None}
    VOL_PREFILTER[0] = False
    if MIN_24H_VOLUME_USDT > 0 and out:
        tk = mexc_get("/api/v1/contract/ticker")
        trows = tk.get("data") if isinstance(tk, dict) else None
        if isinstance(trows, list) and len(trows) >= 50:
            vol = {}
            for t_ in trows:
                try:
                    vol[str(t_["symbol"])] = float(t_.get("amount24") or 0)
                except (KeyError, ValueError, TypeError):
                    pass
            kept = {k: v for k, v in out.items() if vol.get(k, 0) >= MIN_24H_VOLUME_USDT}
            if len(vol) >= 50 and len(kept) >= 10:
                VOL_PREFILTER[0] = True
                out = kept
    return out


def dec_from_price(p):
    if not p or p <= 0:
        return 6
    return max(0, min(10, 4 - int(math.floor(math.log10(p)))))


def get_symbols():
    """-> {api_symbol: {"base":..., "name": "BTCUSDT", "dec": int or None}}"""
    if DATA_SOURCE == "mexc":
        return get_symbols_mexc()
    out = {}
    if DATA_SOURCE == "weex":
        data = weex_get("/capi/v3/market/exchangeInfo")
        if isinstance(data, dict) and "symbols" not in data and isinstance(data.get("data"), dict):
            data = data["data"]
        rows = data.get("symbols") if isinstance(data, dict) else None
        if not rows:
            if not LAST_ERR[0]:
                LAST_ERR[0] = "WEEX exchangeInfo has no 'symbols': %s" % str(data)[:150]
            return {}
        for x in rows:
            sym = str(x.get("symbol", "")).upper()
            if not sym.endswith("USDT") or str(x.get("quoteAsset", "USDT")).upper() != "USDT":
                continue
            ctype = str(x.get("contractType", "PERPETUAL")).upper()
            if ctype not in ("PERPETUAL", "TRADIFI_PERPETUAL"):
                continue
            if ONLY_CRYPTO and ctype != "PERPETUAL":
                continue
            if sym in EXCLUDE:
                continue
            try:
                dec = int(x.get("pricePrecision"))
            except (TypeError, ValueError):
                dec = None
            out[sym] = {"base": str(x.get("baseAsset") or sym[:-4]).upper(), "name": sym, "dec": dec}
        return out
    info = api_get("/fapi/v1/exchangeInfo")
    if not info:
        return {}
    for s in info["symbols"]:
        if s.get("contractType") != "PERPETUAL" or s.get("status") != "TRADING" or s.get("quoteAsset") != "USDT":
            continue
        if ONLY_CRYPTO and s.get("underlyingType", "COIN") != "COIN":
            continue
        if s["symbol"] in EXCLUDE:
            continue
        tick = "0.01"
        for f in s.get("filters", []):
            if f.get("filterType") == "PRICE_FILTER":
                tick = f.get("tickSize", tick)
        dec = len(tick.rstrip("0").split(".")[1]) if "." in tick.rstrip("0") else 0
        out[s["symbol"]] = {"base": s["baseAsset"], "name": s["symbol"], "dec": dec}
    if MIN_24H_VOLUME_USDT > 0:
        tk = api_get("/fapi/v1/ticker/24hr") or []
        vol = {x["symbol"]: float(x["quoteVolume"]) for x in tk}
        out = {k: v for k, v in out.items() if vol.get(k, 0) >= MIN_24H_VOLUME_USDT}
    return out


def to_api_symbol(name):
    name = name.upper()
    if DATA_SOURCE == "mexc":
        return name[:-4] + "_USDT" if name.endswith("USDT") else name
    return name

def _aggregate_1h_to_2h(h1):
    if not h1:
        return None
    out = []
    # 1h candles ko 2-2 mila kar 2h banao (even-hour UTC boundary par start)
    for i in range(len(h1) - 1):
        t = h1[i][0]
        if (t // (2 * 3600 * 1000)) * (2 * 3600 * 1000) != t:
            continue
        if h1[i + 1][0] - t != 3600 * 1000:
            continue
        o = h1[i][1]
        h = max(h1[i][2], h1[i + 1][2])
        l = min(h1[i][3], h1[i + 1][3])
        c = h1[i + 1][4]
        v = h1[i][5] + h1[i + 1][5]
        q = h1[i][6] + h1[i + 1][6]
        out.append([t, o, h, l, c, v, q])
    return out or None


def fetch_klines(sym, interval, limit):
    """-> ascending list of [open_ms, o, h, l, c, volume, quote_volume] (floats) or None"""
    if interval == "2h" and DATA_SOURCE == "mexc":
        h1 = fetch_klines(sym, "1h", limit * 2 + 2)
        return _aggregate_1h_to_2h(h1)
    if DATA_SOURCE == "mexc":
        mi = MEXC_INT.get(interval)
        if not mi:
            return None
        start = int(time.time() - (min(limit, 1990) + 2) * TF_MIN[interval] * 60)
        js = mexc_get("/api/v1/contract/kline/" + sym, {"interval": mi, "start": start})
        d = js.get("data") if isinstance(js, dict) else None
        if not isinstance(d, dict) or not d.get("time"):
            return None
        nn = len(d["time"])
        use_real = MEXC_REAL and d.get("realOpen") and len(d["realOpen"]) == nn
        ko, kh, kl_, kc = ("realOpen", "realHigh", "realLow", "realClose") if use_real else ("open", "high", "low", "close")
        out = []
        try:
            for i in range(nn):
                c_ = float(d[kc][i])
                v_ = float(d["vol"][i])
                q_ = float(d["amount"][i]) if d.get("amount") else v_ * c_
                out.append([int(d["time"][i]) * 1000, float(d[ko][i]), float(d[kh][i]), float(d[kl_][i]), c_, v_, q_])
        except (ValueError, IndexError, TypeError, KeyError):
            return None
        return out or None
    if DATA_SOURCE == "weex":
        data = weex_get("/capi/v3/market/klines", {"symbol": sym, "interval": interval, "limit": min(limit, 1000)})
        if isinstance(data, dict):
            data = data.get("data")
        if not data or not isinstance(data, list):
            return None
        out = []
        for k in data:
            try:
                ts = int(float(k[0]))
                if ts < 100000000000:
                    ts *= 1000
                v = float(k[5])
                qv = float(k[7]) if len(k) > 7 else v * float(k[4])
                out.append([ts, float(k[1]), float(k[2]), float(k[3]), float(k[4]), v, qv])
            except (ValueError, IndexError, TypeError):
                continue
        out.sort(key=lambda r: r[0])
        return out or None
    kl = api_get("/fapi/v1/klines", {"symbol": sym, "interval": interval, "limit": limit})
    if not kl:
        return None
    return [[int(k[0]), float(k[1]), float(k[2]), float(k[3]), float(k[4]), float(k[5]), float(k[7])] for k in kl]


def get_weex_map():
    """{base coin: (weex symbol, price precision)} of WEEX USDT perpetuals, or None if unavailable."""
    if DATA_SOURCE == "weex":
        return None
    try:
        data = weex_get("/capi/v3/market/exchangeInfo")
        rows = data.get("symbols") if isinstance(data, dict) else None
        if not rows:
            return None
        out = {}
        for x in rows:
            if str(x.get("quoteAsset", "")).upper() != "USDT" or str(x.get("contractType", "PERPETUAL")).upper() != "PERPETUAL":
                continue
            try:
                prec = int(x.get("pricePrecision"))
            except (TypeError, ValueError):
                prec = None
            out[str(x.get("baseAsset", "")).upper()] = (str(x.get("symbol", "")).upper(), prec)
        return out or None
    except Exception:
        return None


_PREFIX = (("1000000", 1000000), ("100000", 100000), ("10000", 10000), ("1000", 1000))


def weex_match(base, wmap):
    """-> ((weex_symbol, precision), price_multiplier) or None. multiplier: WEEX price = our price x multiplier."""
    if not wmap:
        return None
    b = base.upper()
    if b in wmap:
        return wmap[b], 1
    for pre, m in _PREFIX:
        if (pre + b) in wmap:
            return wmap[pre + b], m
    for pre, m in _PREFIX:
        if b.startswith(pre) and b[len(pre):] in wmap:
            return wmap[b[len(pre):]], 1.0 / m
    return None


HTF_CACHE = {}


def get_htf(sym, now_ts):
    boundary = int(now_ts // (HTF_MINUTES * 60)) * HTF_MINUTES * 60
    ent = HTF_CACHE.get(sym)
    if ent and ent[0] == boundary:
        return ent[1]
    kl = fetch_klines(sym, "4h" if HTF_MINUTES == 240 else "%dm" % HTF_MINUTES, 1000)
    if not kl:
        return None
    now_ms = int(now_ts * 1000)
    kl = [k for k in kl if k[0] + HTF_MINUTES * 60000 <= now_ms]
    if len(kl) < 40:
        return None
    H = build_htf(kl)
    HTF_CACHE[sym] = (boundary, H)
    return H


def market_like(kl, tfmin):
    """Stock / forex style contracts have flat (no range) candles in off-hours; crypto does not."""
    if not STOCKLIKE_CHECK or tfmin >= 10080:
        return False
    n = 30 if tfmin >= 1440 else max(10, int(7 * 1440 / tfmin))
    seg = kl[-n:]
    if len(seg) < 10:
        return False
    flat = sum(1 for k in seg if k[2] == k[3])
    return flat / float(len(seg)) >= STOCKLIKE_FLAT_RATIO


def load_data(sym, tf, now_ts, require_fresh=True):
    tfmin = TF_MIN[tf]
    tf_ms = tfmin * 60000
    now_ms = int(now_ts * 1000)
    kl = fetch_klines(sym, tf, LTF_LIMIT)
    if not kl:
        return None
    kl = [k for k in kl if k[0] + tf_ms <= now_ms]            # closed candles only
    if len(kl) < MIN_BARS:
        return None
    LOADED[0] += 1
    if ONLY_CRYPTO and market_like(kl, tfmin):
        FLATX.append(sym)
        return None
    if require_fresh and now_ms - (kl[-1][0] + tf_ms) > ONCE_WINDOW * 1000:
        return None                                           # last closed candle is old: nothing "fresh" here
    FRESH[0] += 1
    if MIN_24H_VOLUME_USDT > 0 and not VOL_PREFILTER[0]:
        k24 = max(1, 1440 // tfmin)
        q24 = sum(k[6] for k in kl[-k24:]) * (1440.0 / (k24 * tfmin))
        if q24 < MIN_24H_VOLUME_USDT:
            return None
    H = build_htf(kl) if tfmin == HTF_MINUTES else get_htf(sym, now_ts)
    if not H:
        return None
    t = [int(k[0]) for k in kl]
    D = {
        "t": t,
        "o": [float(k[1]) for k in kl],
        "h": [float(k[2]) for k in kl],
        "l": [float(k[3]) for k in kl],
        "c": [float(k[4]) for k in kl],
        "v": [float(k[5]) for k in kl],
    }
    D["hEma"], D["hVol"], D["hAvg"], D["hBull"], D["hBear"] = align_htf(t, tf_ms, H)
    return D


# ------------------------------------------------------------
# Telegram + state
# ------------------------------------------------------------
def ntfy_send(text):
    if not NTFY_TOPIC:
        return False
    for attempt in range(3):
        try:
            r = requests.post("https://ntfy.sh/" + NTFY_TOPIC, data=text.encode("utf-8"),
                              headers={"Title": "JK Signal", "Priority": "high"}, timeout=20)
            if r.status_code == 200:
                return True
            print("ntfy error:", r.status_code, r.text[:100])
        except requests.RequestException as ex:
            print("ntfy network error:", ex)
        time.sleep(2)
    return False


def tg_send(text):
    ok_tg = tg_only(text) if TELEGRAM_TOKEN and TELEGRAM_CHAT_ID else False
    ok_nt = ntfy_send(text)
    if not (ok_tg or ok_nt):
        PROBLEM[0] = True
        print("!! message NOT delivered (Telegram token / chat id / network problem)")
    return ok_tg or ok_nt


def tg_only(text):
    for attempt in range(3):
        try:
            r = requests.post("https://api.telegram.org/bot%s/sendMessage" % TELEGRAM_TOKEN,
                              data={"chat_id": TELEGRAM_CHAT_ID, "text": text}, timeout=20)
            if r.status_code == 200:
                return True
            if r.status_code == 429:
                time.sleep(int(r.json().get("parameters", {}).get("retry_after", 5)))
                continue
            print("Telegram error:", r.status_code, r.text[:200])
            return False
        except requests.RequestException as ex:
            print("Telegram network error:", ex)
            time.sleep(3)
    return False


def find_prev_signal(events, last_i):
    """STATELESS previous signal: latest alert-worthy event on an EARLIER candle than last_i (any side).
    Uses the full simulated history, so no memory file is needed."""
    best = None
    for e in events:
        if e[0] >= last_i or not ENG_ALERT[e[1]] or (e[2] == 4 and not ALERT_SLOT_C):
            continue
        if best is None or e[0] > best[0]:        # latest candle wins; on a tie the first (main slot) event stays
            best = e
    if best is None:
        return None
    return {"side": best[3], "engine": ENG_NAMES[best[1]]}


def format_prev_signal(prev_entry):
    if not isinstance(prev_entry, dict) or prev_entry.get("side") not in ("LONG", "SHORT") or not prev_entry.get("engine"):
        return "None"
    side_label = "Long" if prev_entry["side"] == "LONG" else "Short"
    return "%s (%s)" % (side_label, prev_entry["engine"])


def load_state():
    """Memory of what was already sent / scanned (deduplication)."""
    try:
        with open(STATE_FILE, "r") as f:
            st = json.load(f)
    except Exception:
        return {}
    if not isinstance(st, dict):
        return {}
    cutoff = (time.time() - 10 * 86400) * 1000
    out = {}
    for k, v in st.items():
        if isinstance(v, (int, float)) and v >= cutoff:
            out[k] = v
    return out


def save_state(st):
    tmp_path = STATE_FILE + ".tmp"
    try:
        with open(tmp_path, "w") as f:
            json.dump(st, f)
            f.flush()
            os.fsync(f.fileno())
        os.replace(tmp_path, STATE_FILE)
    except Exception as ex:
        print("state save error:", ex)
        try:
            if os.path.exists(tmp_path):
                os.remove(tmp_path)
        except OSError:
            pass


def fmt(x, dec):
    return ("{:,.%df}" % dec).format(x)


def tf_label(tf):
    return tf.upper()


def build_message(name, tf, side, evs, dec, wm, wmap_known, last_close, prev_signal=None):
    """wm = ((weex_symbol, weex_precision), price_multiplier) or None

    🟢 LONG | DOTUSDT.P | 1H
    Engine: Sniper
    Previous Signal: Short (Elite)

    EN: 0.5470
    SL: 0.5276 (3.5%)
    TP1: 0.5664
    TP2: 0.5864
    TP3: 0.6072
    Current Price: 0.5443
    """
    icon = "🟢" if side == "LONG" else "🔴"
    shown = name
    mult = 1
    wdec = None
    tag = ""
    if wmap_known:
        if wm:
            (wsym, wdec), mult = wm
            if wsym and wsym != name:
                shown = wsym                       # trade it under the WEEX name (prices already converted to the WEEX unit)
        else:
            tag = " | WEEX❌"
    engine_name = ENG_NAMES[evs[0][1]] if evs else "None"
    lines = [
        "%s %s | %s.P | %s%s" % (icon, side, shown, tf_label(tf), tag),
        "Engine: %s" % engine_name,
        "Previous Signal: %s" % format_prev_signal(prev_signal),
        "",
    ]

    def f(x):
        v = x * mult
        d = wdec if wdec is not None else (dec if (dec is not None and mult == 1) else dec_from_price(v))
        return fmt(v, d)

    if SHOW_LEVELS:
        groups = []                                # engines that share exactly the same levels are shown once
        for ev in evs:
            key = tuple(round(x, 10) for x in ev[4:9])
            for g in groups:
                if g[0] == key:
                    g[1].append(ev)
                    break
            else:
                groups.append((key, [ev]))
        for key, gev in groups:
            ev = gev[0]
            if len(groups) > 1:
                lines.append("— " + ", ".join(runner_tag(e) for e in gev))
            risk = abs(ev[5] - ev[4]) / ev[4] * 100.0
            lines += ["EN: " + f(ev[4]), "SL: %s (%.1f%%)" % (f(ev[5]), risk),
                      "TP1: " + f(ev[6]), "TP2: " + f(ev[7]), "TP3: " + f(ev[8])]
        lines.append("Current Price: " + f(last_close))
    if SHOW_ENGINE or not SHOW_LEVELS:
        lines.append("Engine: " + ", ".join(runner_tag(e) for e in evs))
    return "\n".join(lines)


# ------------------------------------------------------------
# Scan
# ------------------------------------------------------------
def scan_symbol(sym, tf, now_ts):
    D = load_data(sym, tf, now_ts)
    if not D:
        return None
    ev = simulate(D, TF_MIN[tf], tf)
    last_i = len(D["c"]) - 1
    if BLOCK_OPPOSITE_SAME_TF:
        sides = set(e[3] for e in ev if e[0] == last_i and ENG_ALERT[e[1]] and not (e[2] == 4 and not ALERT_SLOT_C))
        if len(sides) > 1:                          # LONG and SHORT on the same candle = same entry price: no trade
            CONFLICT[0] += 1
            return None
    prev = find_prev_signal(ev, last_i)             # must run BEFORE dedupe_last_bar (that keeps only the last candle)
    ev = dedupe_last_bar(ev, last_i)
    if not ev:
        return None
    return sym, D["t"][-1], ev, D["c"][-1], prev


_LAST_BLOCK_MSG = [0.0]


def notify_problem(text):
    if time.time() - _LAST_BLOCK_MSG[0] > 6 * 3600:
        _LAST_BLOCK_MSG[0] = time.time()
        tg_send("⚠️ JK Bot problem: " + text)


def notify_blocked(err):
    PROBLEM[0] = True
    print(err)
    if time.time() - _LAST_BLOCK_MSG[0] > 6 * 3600:
        _LAST_BLOCK_MSG[0] = time.time()
        tg_send("⚠️ Bot data nahi le pa raha: %s\n(DATA_SOURCE=%s). Server ka region/network badal kar dekhein." % (err, DATA_SOURCE))


def scan(tf, state, wmap):
    global DATA_SOURCE
    now_ts = time.time()
    try:
        syms = get_symbols()
    except RuntimeError as err:
        syms = None
        if FALLBACK_SOURCE and FALLBACK_SOURCE != DATA_SOURCE and FALLBACK_SOURCE in ("mexc", "weex", "binance"):
            print(err)
            tg_send("⚠️ %s\nBot ab %s ke data par chal raha hai (volume / prices thore alag ho sakte hain)." % (err, FALLBACK_SOURCE.upper()))
            DATA_SOURCE = FALLBACK_SOURCE
            HTF_CACHE.clear()
            wmap = None
            try:
                syms = get_symbols()
            except RuntimeError as err2:
                notify_blocked(err2)
                return
        else:
            notify_blocked(err)
            return
    if not syms:
        print("symbol list failed: %s" % LAST_ERR[0])
        PROBLEM[0] = True
        notify_problem("symbol list failed (%s). Last error: %s" % (DATA_SOURCE, LAST_ERR[0] or "none"))
        return
    if ONLY_WEEX and wmap:
        syms = {k: v for k, v in syms.items() if weex_match(v["base"], wmap)}
    t0 = time.time()
    print("[%s] scanning %d coins on %s (%s) ..." % (datetime.now(PKT).strftime("%H:%M:%S"), len(syms), tf, DATA_SOURCE))
    found = []
    LOADED[0] = FRESH[0] = STALE[0] = CONFLICT[0] = 0
    FLATX[:] = []
    with ThreadPoolExecutor(max_workers=WORKERS) as ex:
        futs = [ex.submit(scan_symbol, s_, tf, now_ts) for s_ in syms]
        for fu in futs:
            try:
                res = fu.result()
            except RuntimeError as err:
                if FALLBACK_SOURCE and FALLBACK_SOURCE != DATA_SOURCE and FALLBACK_SOURCE in ("mexc", "weex", "binance"):
                    print(err)
                    tg_send("⚠️ %s\nBot ab %s ke data par chal raha hai (volume / prices thore alag ho sakte hain)." % (err, FALLBACK_SOURCE.upper()))
                    DATA_SOURCE = FALLBACK_SOURCE
                    HTF_CACHE.clear()
                    return scan(tf, state, None)
                notify_blocked(err)
                return
            except Exception as err:
                print("symbol error:", err)
                continue
            if res:
                found.append(res)
    if LOADED[0] == 0:
        PROBLEM[0] = True
        print("no candles loaded for any coin. Last error: %s" % LAST_ERR[0])
        notify_problem("0 of %d coins returned candles (%s). Last error: %s" % (len(syms), DATA_SOURCE, LAST_ERR[0] or "none"))
        return
    msgs = []
    for sym, bar_t, evs, last_close, prev_sig in found:
        info = syms[sym]
        wm = weex_match(info["base"], wmap) if wmap else None
        for side in ("LONG", "SHORT"):
            se = [e for e in evs if e[3] == side]
            if not se:
                continue
            key = "%s|%s|%s" % (sym, tf, side)
            if not FORCE_RESCAN and state.get(key) == bar_t:
                continue                                   # already sent for this candle
            engine_name = ENG_NAMES[se[0][1]]
            msgs.append((key, sym, side, engine_name, bar_t, build_message(info["name"], tf, side, se, info["dec"], wm, bool(wmap), last_close, prev_sig)))
    stats = ("contracts %d | non-crypto skipped %d + stock-like %d | candles loaded %d | fresh %d | "
             "stale skipped %d | opposite-signal skipped %d | signals %d" % (len(syms), len(EXCLUDED), len(FLATX), LOADED[0], FRESH[0], STALE[0], CONFLICT[0], len(msgs)))
    print("done in %ds | %s" % (time.time() - t0, stats))
    if SCAN_SUMMARY:
        extra = ""
        skipped = [n for n, _ in EXCLUDED][:12] + FLATX[:12]
        if skipped:
            extra = "\nSkipped as non-crypto (examples): " + ", ".join(skipped[:18])
        tg_send("ℹ️ Scan done (%s, %s)\n%s%s" % (tf_label(tf), DATA_SOURCE, stats.replace(" | ", "\n"), extra))
    send = msgs if MAX_SIGNALS <= 0 else msgs[:MAX_SIGNALS]
    for key, sym, side, engine_name, bar_t, m in send:
        if tg_send(m):
            state[key] = bar_t                             # remember only what was really delivered
        time.sleep(1.1)
    if MAX_SIGNALS > 0 and len(msgs) > MAX_SIGNALS:
        rest = msgs[MAX_SIGNALS:]
        if tg_send("➕ %d more signals (%s):\n%s" % (len(rest), tf_label(tf), "\n".join(m.split("\n")[0] for _, _, _, _, _, m in rest[:60]))):
            for key, sym, side, engine_name, bar_t, _ in rest:
                state[key] = bar_t
    save_state(state)


class _Health(BaseHTTPRequestHandler):
    def _ok(self):
        self.send_response(200)
        self.send_header("Content-Type", "text/plain; charset=utf-8")
        self.end_headers()

    def do_GET(self):
        self._ok()
        self.wfile.write(b"Bot is running!")

    def do_HEAD(self):
        self._ok()

    def log_message(self, *args):
        pass


def start_health_server():
    """Render needs an open web port; UptimeRobot pings it so the free service never sleeps."""
    port = os.environ.get("PORT")
    if not port:
        return
    srv = HTTPServer(("0.0.0.0", int(port)), _Health)
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    print("health server on port", port)


# Candle alignment: 1h / 4h are UTC aligned. 1d / 1w depend on the exchange (UTC or UTC+8), so both are watched.
TF_OFFSETS = {"1d": [0, 16 * 3600], "1w": [4 * 86400, 4 * 86400 - 8 * 3600]}


def tf_boundaries(tf, now):
    period = TF_MIN[tf] * 60
    return [int((now - off) // period) * period + off for off in TF_OFFSETS.get(tf, [0])]


def run_forever(once=False):
    if once and not ((TELEGRAM_TOKEN and TELEGRAM_CHAT_ID) or NTFY_TOPIC):
        print("ERROR: TELEGRAM_TOKEN / CHAT_ID are empty. Check the GitHub Secrets names (exact spelling).")
        sys.exit(1)
    for tf in TIMEFRAMES:
        if tf not in TF_MIN or (DATA_SOURCE == "mexc" and tf not in MEXC_INT and tf != "2h"):
            print("ERROR: timeframe %s is not supported" % tf)
            sys.exit(1)
    state = load_state()
    wmap = get_weex_map()
    wmap_ts = time.time()
    if DATA_SOURCE != "weex":
        print("WEEX list:", "OK (%d coins)" % len(wmap) if wmap else "not available (WEEX tags disabled)")
    if not once:
        tg_send("✅ JK Signal Bot started | TF: %s | source: %s" % (", ".join(tf_label(x) for x in TIMEFRAMES), DATA_SOURCE))
    last = {}
    while True:
        try:
            now = time.time()
            if now - wmap_ts > 6 * 3600:
                wmap = get_weex_map() or wmap
                wmap_ts = now
            for tf in TIMEFRAMES:
                due = []
                for idx, boundary in enumerate(tf_boundaries(tf, now)):
                    if now < boundary + DELAY_AFTER_CLOSE:
                        continue
                    if once:
                        mark = "scanned|%s|%d" % (tf, idx)
                        if now - boundary <= ONCE_WINDOW and (FORCE_RESCAN or state.get(mark) != boundary * 1000):
                            due.append((mark, boundary))
                    elif boundary > last.get((tf, idx), 0):
                        last[(tf, idx)] = boundary
                        due.append((None, boundary))
                if due:
                    before = PROBLEM[0]
                    PROBLEM[0] = False
                    scan(tf, state, wmap)
                    ok = not PROBLEM[0]
                    PROBLEM[0] = PROBLEM[0] or before
                    if once and ok:
                        for mark, boundary in due:
                            state[mark] = boundary * 1000      # this candle is done: later runs skip it
                        save_state(state)
            if once:
                save_state(state)
                if PROBLEM[0]:
                    print("Finished WITH PROBLEMS - see messages above.")
                    sys.exit(1)
                return
        except Exception as ex:
            print("loop error:", ex)
            time.sleep(10)
        time.sleep(3)


def get_chat_id():
    try:
        r = requests.get("https://api.telegram.org/bot%s/getUpdates" % TELEGRAM_TOKEN, timeout=20)
        data = r.json()
    except Exception as ex:
        print("Telegram unreachable (turn VPN on):", ex)
        return
    if not data.get("ok"):
        print("Telegram error:", data)
        return
    seen = {}
    for u in data.get("result", []):
        m = u.get("message") or u.get("channel_post") or u.get("my_chat_member") or {}
        ch = m.get("chat")
        if ch:
            seen[ch["id"]] = ch.get("first_name") or ch.get("title") or ch.get("username") or ""
    if not seen:
        print("Koi message nahi mila. Telegram mein apne bot (@JKs_Signal_Bot) ko kholein, START dabayein, 'hi' likhein, phir ye command dobara chalayein.")
        return
    for cid, name in seen.items():
        print("YOUR CHAT ID: %s   (%s)" % (cid, name))


def check(sym, tf):
    now_ts = time.time()
    sym = to_api_symbol(sym)
    D = load_data(sym, tf, now_ts, require_fresh=False)
    if not D:
        print("could not load data (%s)" % (LAST_ERR[0] or "not enough candles / filtered out"))
        return
    ev = simulate(D, TF_MIN[tf], tf)
    print("Last signals for %s %s (time = candle OPEN time, UTC+5 like your chart):" % (sym, tf))
    for e in ev[-25:]:
        dt = datetime.fromtimestamp(D["t"][e[0]] / 1000, PKT).strftime("%Y-%m-%d %H:%M")
        print("%s | %-5s | %-34s | E %.6g SL %.6g TP %.6g/%.6g/%.6g%s" % (
            dt, e[3], runner_tag(e), e[4], e[5], e[6], e[7], e[8], "  [TP already hit]" if e[9] else ""))


def list_symbols():
    syms = get_symbols()
    print("source:", DATA_SOURCE, "| included crypto contracts:", len(syms), "| skipped as non-crypto:", len(EXCLUDED))
    print("\nSKIPPED (name - reason):")
    for n, why in EXCLUDED:
        print("  %s - %s" % (n, why))
    print("\nINCLUDED:")
    print(", ".join(v["name"] for v in syms.values()))


# ------------------------------------------------------------
# STUDY & BACKTEST (research only - does NOT affect live Telegram alerts)
# Adds:
#   1) 1:1 (TP1) + stage breakdown (SL, BE, TP1-TSL/TP2s, TP2-TSL, TP3, FLIP at stages 0/1/2) & weighted R
#   2) ALERT vs OPEN entry comparison + X gap (entry adjustment delta in R)
#   3) Close-confirmed vs Next-candle survival vs Combo comparison
#   4) HTF + LTF price/candle momentum confirmation (1h=15m+5m, 2h=1h+30m, 4h=2h+1h, 1d=12h+4h, 1w=3d+1d)
# ------------------------------------------------------------
STUDY_ENTRY_FIX = os.environ.get("STUDY_ENTRY_FIX", "1") == "1"   # study: entry = price at alert time (fixed) instead of previous close
STUDY_DAYS = int(os.environ.get("STUDY_DAYS", "14"))
STUDY_COINS = int(os.environ.get("STUDY_COINS", "12"))
STUDY_TFS = [x.strip().lower() for x in os.environ.get("STUDY_TFS", "1h,2h,4h,1d,1w").split(",") if x.strip()]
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
    "4h": "Hour4",
    "1d": "Day1",
}


def mexc_rows(d):
    nn = len(d["time"])
    use_real = MEXC_REAL and d.get("realOpen") and len(d["realOpen"]) == nn
    ko, kh, kl_, kc = ("realOpen", "realHigh", "realLow", "realClose") if use_real else ("open", "high", "low", "close")
    out = []
    for i in range(nn):
        c_ = float(d[kc][i])
        v_ = float(d["vol"][i])
        q_ = float(d["amount"][i]) if d.get("amount") else v_ * c_
        out.append([int(d["time"][i]) * 1000, float(d[ko][i]), float(d[kh][i]), float(d[kl_][i]), c_, v_, q_])
    return out


def fetch_sub_tf_rows(sym, sub_tf, start_s, end_s):
    if sub_tf == "2h":
        h1 = fetch_sub_tf_rows(sym, "1h", start_s - 3600, end_s)
        return _aggregate_1h_to_2h(h1) or []
    if sub_tf == "12h":
        h4 = fetch_sub_tf_rows(sym, "4h", start_s - 14400, end_s)
        if not h4:
            return []
        step = 12 * 3600 * 1000
        out = []
        for i in range(len(h4) - 2):
            ts = int(h4[i][0])
            if (ts // step) * step != ts:
                continue
            if int(h4[i + 1][0]) - ts == 14400000 and int(h4[i + 2][0]) - ts == 28800000:
                out.append([
                    ts, h4[i][1], max(h4[i][2], h4[i + 1][2], h4[i + 2][2]),
                    min(h4[i][3], h4[i + 1][3], h4[i + 2][3]), h4[i + 2][4],
                    h4[i][5] + h4[i + 1][5] + h4[i + 2][5], h4[i][6] + h4[i + 1][6] + h4[i + 2][6],
                ])
        return out
    if sub_tf == "3d":
        d1 = fetch_sub_tf_rows(sym, "1d", start_s - 86400, end_s)
        if not d1:
            return []
        step = 3 * 86400 * 1000
        out = []
        for i in range(len(d1) - 2):
            ts = int(d1[i][0])
            if (ts // step) * step != ts:
                continue
            if int(d1[i + 1][0]) - ts == 86400000 and int(d1[i + 2][0]) - ts == 172800000:
                out.append([
                    ts, d1[i][1], max(d1[i][2], d1[i + 1][2], d1[i + 2][2]),
                    min(d1[i][3], d1[i + 1][3], d1[i + 2][3]), d1[i + 2][4],
                    d1[i][5] + d1[i + 1][5] + d1[i + 2][5], d1[i][6] + d1[i + 1][6] + d1[i + 2][6],
                ])
        return out
    mi = _SUB_TF_MEXC.get(sub_tf)
    sec = _SUB_TF_SEC.get(sub_tf)
    if not mi or not sec:
        return []
    rows = {}
    a = int(start_s)
    step_span = max(sec * 900, 1900 * sec)
    while a < int(end_s):
        b = int(min(end_s, a + step_span))
        js = mexc_get("/api/v1/contract/kline/" + sym, {"interval": mi, "start": a, "end": b})
        d = js.get("data") if isinstance(js, dict) else None
        if isinstance(d, dict) and d.get("time"):
            try:
                for r in mexc_rows(d):
                    rows[r[0]] = r
            except (ValueError, IndexError, TypeError, KeyError):
                pass
        if b <= a:
            break
        a = b
    return [rows[k] for k in sorted(rows)]


def fetch_m5(sym, start_s, end_s):
    return fetch_sub_tf_rows(sym, "5m", start_s, end_s)


def _ltf_bar_momentum(rows, sub_tf, t_open_ms, t_close_ms, side):
    if not rows:
        return None
    sec = _SUB_TF_SEC.get(sub_tf)
    if not sec:
        return None
    sub_ms = sec * 1000
    closed = [r for r in rows if int(r[0]) + sub_ms <= t_close_ms]
    if not closed:
        return None
    in_win = [r for r in closed if int(r[0]) >= t_open_ms - sub_ms]
    bars = in_win if in_win else closed[-2:]
    last_r = bars[-1]
    dir_ok = (last_r[4] > last_r[1]) if side == "LONG" else (last_r[4] < last_r[1])
    if len(bars) >= 2:
        prev_r = bars[-2]
        step_ok = (last_r[4] > prev_r[4]) if side == "LONG" else (last_r[4] < prev_r[4])
        return bool(dir_ok or step_ok)
    return bool(dir_ok)


def _ltf_combo_confirm(sub_map, tf, t_open_ms, t_close_ms, side):
    pair = LTF_MOM_MAP.get(tf)
    if not pair:
        return True, True
    s1, s2 = pair
    c1 = _ltf_bar_momentum(sub_map.get(s1), s1, t_open_ms, t_close_ms, side)
    c2 = _ltf_bar_momentum(sub_map.get(s2), s2, t_open_ms, t_close_ms, side)
    vals = [v for v in (c1, c2) if v is not None]
    if not vals:
        return False, False
    return all(vals), any(vals)


def _metrics(e, price):
    en, sl, tp3 = e[4], e[5], e[8]
    risk = abs(sl - en)
    if e[3] == "LONG":
        moved, rem_risk, rem_reward = price - en, price - sl, tp3 - price
    else:
        moved, rem_risk, rem_reward = en - price, sl - price, price - tp3
    return moved / risk, (rem_reward / rem_risk if rem_risk > 0 else NAN)

def study_compute(args):
    sym, tf, hist, m5, htf_rows, period_start, now_ts, sub_map = args
    sub_map = sub_map or {}
    tfmin = TF_MIN[tf]
    tf_s = tfmin * 60
    tf_ms = tf_s * 1000
    nsnap = tf_s // 300
    cur = int(now_ts // tf_s) * tf_s
    ncand = int((cur - period_start) // tf_s)
    H = build_htf(htf_rows)
    groups = {}
    for r in m5:
        k = int((r[0] // 1000 - period_start) // tf_s)
        if 0 <= k < ncand:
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
            ev = simulate(D, tfmin, tf, STUDY_SIM, STUDY_ENTRY_FIX)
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
        lines.append("STUDY %s (LTF check: %s+%s) | %d coins | %d days | MEXC | scan = every 5 min" % (
            tf_label(tf), pair[0], pair[1], ncoins, STUDY_DAYS))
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
    lines.append("Entry model: %s" % ("FIXED (entry/ATR/SL/TP at alert-time price, signal candle cannot hit TP/SL)" if STUDY_ENTRY_FIX else "OLD (entry = previous candle close)"))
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
        print("symbol list failed: %s" % LAST_ERR[0])
        sys.exit(1)
    tk = mexc_get("/api/v1/contract/ticker")
    vol = {}
    for t_ in (tk.get("data") if isinstance(tk, dict) else None) or []:
        try:
            vol[str(t_["symbol"])] = float(t_.get("amount24") or 0)
        except (KeyError, ValueError, TypeError):
            pass
    top = sorted(syms, key=lambda x: -vol.get(x, 0))[:STUDY_COINS]
    print("study coins:", ", ".join(syms[x]["name"] for x in top))
    tasks = []
    starts = {}
    for tf in STUDY_TFS:
        tf_s = TF_MIN[tf] * 60
        cur = int(now_ts // tf_s) * tf_s
        starts[tf] = cur - int(STUDY_DAYS * 86400 // tf_s) * tf_s
    m5_from = min(starts.values())
    needed_subs = sorted({s for tf in STUDY_TFS for s in LTF_MOM_MAP.get(tf, ())})
    for sym in top:
        htf = [k for k in (fetch_klines(sym, "4h", 1000) or []) if k[0] + 4 * 3600 * 1000 <= now_ms]
        m5 = fetch_m5(sym, m5_from, int(now_ts))
        sub_map = {"5m": m5}
        for s_tf in needed_subs:
            if s_tf == "5m":
                continue
            sub_map[s_tf] = fetch_sub_tf_rows(sym, s_tf, m5_from - 4 * 86400, int(now_ts))
        print("  %s: %d x 5m candles, %d x 4h candles" % (syms[sym]["name"], len(m5), len(htf)))
        if len(m5) < 500 or len(htf) < 40:
            continue
        for tf in STUDY_TFS:
            tf_ms = TF_MIN[tf] * 60000
            hist = [k for k in (fetch_klines(sym, tf, 1000) or []) if k[0] + tf_ms <= now_ms and k[0] < starts[tf] * 1000]
            if len(hist) < 300:
                continue
            tasks.append((sym, tf, hist, m5, htf, starts[tf], now_ts, sub_map))
    print("%d (coin, timeframe) jobs; replaying every 5 minutes of %d days ..." % (len(tasks), STUDY_DAYS))
    recs = []
    t0 = time.time()
    try:
        from concurrent.futures import ProcessPoolExecutor
        with ProcessPoolExecutor(max_workers=max(1, min(4, os.cpu_count() or 1))) as ex:
            for res in ex.map(study_compute, tasks):
                recs += res
    except Exception as err:
        print("parallel run failed (%s) - running one by one" % err)
        recs = []
        for tsk in tasks:
            recs += study_compute(tsk)
    print("replay finished in %d s, %d records" % (time.time() - t0, len(recs)))
    lines = study_report(recs, len(top))
    text = "\n".join(lines)
    print("\n" + text)
    chunk = ""
    for ln in lines:
        if len(chunk) + len(ln) > 3500:
            tg_send(chunk)
            chunk = ""
        chunk += ln + "\n"
    if chunk.strip():
        tg_send(chunk)


BT_TFS = [x.strip().lower() for x in os.environ.get("BT_TFS", "1h,2h,4h,1d,1w").split(",") if x.strip()]
BT_COINS = int(os.environ.get("BT_COINS", "0"))
BT_FEE_PCT = float(os.environ.get("BT_FEE_PCT", "0.06"))
BT_CAPS = {"5m": 30, "15m": 90, "30m": 180, "1h": 365, "2h": 730, "4h": 1095, "1d": 1500, "1w": 3650}
BT_MIN_BARS = 100
BT_OUT_DIR = os.environ.get("BT_OUT_DIR", ".")
BT_LTF_CONFIRM = os.environ.get("BT_LTF_CONFIRM", "0") == "1"


def build_htf_full(klines):
    t = [int(k[0]) for k in klines]
    o = [float(k[1]) for k in klines]
    c = [float(k[4]) for k in klines]
    v = [float(k[5]) for k in klines]
    return {"t": t, "o": o, "c": c, "v": v, "ema": ema(c, 200), "avg": sma(v, VOL_LEN)}


def fetch_hist(sym, tf, days, now_ts):
    if tf == "2h":
        return _aggregate_1h_to_2h(fetch_hist(sym, "1h", days, now_ts)) or []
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


def simulate_bt(D, tfmin, tf=None, entry_fix=False):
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
        ep0, atr0 = (c[i], atr[i]) if entry_fix else (c[i - 1], atr[i - 1])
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
                if not (entry_fix and opL):
                    track(A, False, h[i], l[i])
                if not (entry_fix and opS):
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


def trade_outcome(D, i, side, ep0, sl0, t1, t2, t3, entry, kill, policy, fix=False):
    h, l, c = D["h"], D["l"], D["c"]
    n = len(c)
    long_ = side == "LONG"
    # fixed model: the flip is only known at the CLOSE of the opposite-signal candle, so that candle still counts and the exit is its close
    horizon = (min(kill if fix else kill - 1, n - 1)) if kill is not None else n - 1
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

BT_MODELS = ("PINE", "FIX")
# row layout (one row = one signal the bot would send):
#  0 model | 1 tf | 2 coin | 3 engine | 4 side | 5 candle_open_ms | 6 EN | 7 SL | 8 TP1 | 9 TP2 | 10 TP3 | 11 alert_price
#  12 class (SL/BE/TP2s/TP3/FLIP/OPEN) | 13 stage (0 pre-TP1, 1 TP1 hit, 2 TP2 hit, 3 TP3) | 14 exit_ms | 15 bars_held
#  16 R gross (strict order) | 17 R gross (script order) | 18 R in pure 1:1 mode | 19 moved_R (alert price vs EN)


def _inc(cnt, key, k=1):
    cnt[key] = cnt.get(key, 0) + k


def _kept_events(model, D, tfmin, tf, sub_map, cnt):
    """The signals the bot would really send for one coin/timeframe (after alert switches, opposite-block, stale, LTF, dedupe, risk check).
    Shared by Backtest #1 and the exit study so both always use exactly the same signal universe. Returns [(bar_index, event), ...]."""
    fix = model == "FIX"
    tf_ms = tfmin * 60000
    events = simulate_bt(D, tfmin, tf, fix)
    by_bar = {}
    for ev in events:
        by_bar.setdefault(ev[0], []).append(ev)
    c, t = D["c"], D["t"]
    out = []
    for i in sorted(by_bar):
        alertable = [e for e in by_bar[i] if ENG_ALERT[e[1]] and not (e[2] == 4 and not ALERT_SLOT_C)]
        if not alertable:
            continue
        for e in alertable:
            _inc(cnt, "%s|%d|raw" % (model, e[1]))
        opposite_conflict = BLOCK_OPPOSITE_SAME_TF and len(set(e[3] for e in alertable)) > 1
        kept, seen = [], set()
        if opposite_conflict:
            for e in alertable:
                _inc(cnt, "%s|%d|conflict" % (model, e[1]))
        else:
            for e in alertable:
                if SKIP_STALE and (e[9] or not e[10]):
                    _inc(cnt, "%s|%d|stale" % (model, e[1]))
                    continue
                if BT_LTF_CONFIRM:
                    t_open_ms = int(t[i])
                    both_ok, _ = _ltf_combo_confirm(sub_map, tf, t_open_ms, t_open_ms + tf_ms, e[3])
                    if not both_ok:
                        _inc(cnt, "%s|%d|ltf" % (model, e[1]))
                        continue
                key = (e[1], e[3])
                if key in seen:
                    _inc(cnt, "%s|%d|dup" % (model, e[1]))
                    continue
                seen.add(key)
                kept.append(e)
        for e in kept:
            ep0, sl0 = e[4], e[5]
            risk0 = abs(ep0 - sl0)
            if (not math.isfinite(risk0) or risk0 <= 1e-12 * max(1.0, abs(ep0), abs(sl0))
                    or not math.isfinite(c[i]) or not math.isfinite(ep0)):
                _inc(cnt, "%s|%d|invalid" % (model, e[1]))
                continue
            out.append((i, e))
    return out


def _bt_model_rows(model, D, tfmin, tf, name, sub_map, cnt, ctx=None):
    fix = model == "FIX"
    c, t = D["c"], D["t"]
    out = []
    for i, e in _kept_events(model, D, tfmin, tf, sub_map, cnt):
        side, ep0, sl0, t1, t2, t3 = e[3], e[4], e[5], e[6], e[7], e[8]
        alert_px = c[i]
        risk0 = abs(ep0 - sl0)
        st = trade_outcome(D, i, side, ep0, sl0, t1, t2, t3, ep0, e[12], "strict", fix)
        sc = trade_outcome(D, i, side, ep0, sl0, t1, t2, t3, ep0, e[12], "script", fix)
        if st is None or sc is None:
            _inc(cnt, "%s|%d|invalid" % (model, e[1]))
            continue
        cls, stage, j, R, _thirds = st
        if cls == "OPEN":
            r11 = 0.0
            _inc(cnt, "%s|%d|open" % (model, e[1]))
        elif stage >= 1:
            r11 = 1.0
        elif cls == "SL":
            r11 = -1.0
        else:
            r11 = R                      # flipped before TP1 or SL: whatever the exit price gave
        moved = (alert_px - ep0) / risk0 * (1.0 if side == "LONG" else -1.0)
        _inc(cnt, "%s|%d|sent" % (model, e[1]))
        out.append((model, tf, name, e[1], side, t[i], ep0, sl0, t1, t2, t3, alert_px,
                    cls, stage, t[j], j - i, R, sc[3], r11, moved,
                    (_features(ctx, i, side, t[i]) if (ctx is not None and fix) else None)))
    return out


def bt_compute(args):
    a_ = list(args) + [None] * (7 - len(args))
    sym, name, tf, rows, htf_rows, sub_map, btc = a_[:7]
    sub_map = sub_map or {}
    tfmin = TF_MIN[tf]
    tf_ms = tfmin * 60000
    D = {"t": [int(r[0]) for r in rows], "o": [r[1] for r in rows], "h": [r[2] for r in rows],
         "l": [r[3] for r in rows], "c": [r[4] for r in rows], "v": [r[5] for r in rows]}
    H = build_htf_full(htf_rows)
    D["hEma"], D["hVol"], D["hAvg"], D["hBull"], D["hBear"] = align_htf(D["t"], tf_ms, H)
    cnt, out = {}, []
    ctx = _feat_ctx(D, btc, tfmin)
    for model in BT_MODELS:
        out += _bt_model_rows(model, D, tfmin, tf, name, sub_map, cnt, ctx)
    return out, cnt


def bt_stats(rows):
    done = [r for r in rows if r[12] != "OPEN"]
    n = len(done)
    if n == 0:
        return None
    cat = {}
    for r in done:
        k = ("FLIP%d" % min(r[13], 2)) if r[12] == "FLIP" else r[12]
        cat[k] = cat.get(k, 0) + 1
    sl = cat.get("SL", 0)
    tp1 = sum(1 for r in done if r[13] >= 1)
    tp2 = sum(1 for r in done if r[13] >= 2)
    tp3 = sum(1 for r in done if r[13] >= 3)
    Rm = [r[16] for r in done]
    gp = sum(x for x in Rm if x > 0)
    gl = -sum(x for x in Rm if x < 0)
    r11 = [r[18] for r in done]
    return {
        "n": n, "open": len(rows) - n, "cat": cat, "tp1": tp1, "tp2": tp2, "tp3": tp3,
        "wr11": (100.0 * tp1 / (tp1 + sl)) if (tp1 + sl) else float("nan"),
        "avg11": sum(r11) / n, "avgm": sum(Rm) / n, "avgs": sum(r[17] for r in done) / n,
        "sum": sum(Rm), "pf": (gp / gl) if gl > 0 else float("inf"),
        "bars": _med([r[15] for r in done]),
    }


def _pct(st, k):
    return 100.0 * st["cat"].get(k, 0) / st["n"]


def _bt_row(label, st, share=None):
    if not st:
        return "  %-9s no closed trades" % label
    sh = (" (%.0f%% of TF)" % share) if share is not None else ""
    flip_after = _pct(st, "FLIP1") + _pct(st, "FLIP2")
    return ("  %-9s n=%d%s | SL %.0f%% | flip before TP1 %.0f%% | reach TP1(1:1) %.0f%% = trail-BE %.0f%% + trail-TP2 %.0f%% + TP3 %.0f%% + flip after %.0f%% "
            "| reach TP2 %.0f%% TP3 %.0f%% | 1:1 win-rate %.0f%% avg %+.2fR | managed avg %+.2fR (script-order %+.2fR) sum %+.0fR PF %.2f | median hold %g bars" % (
                label, st["n"], sh, _pct(st, "SL"), _pct(st, "FLIP0"), 100.0 * st["tp1"] / st["n"],
                _pct(st, "BE"), _pct(st, "TP2s"), _pct(st, "TP3"), flip_after,
                100.0 * st["tp2"] / st["n"], 100.0 * st["tp3"] / st["n"],
                st["wr11"], st["avg11"], st["avgm"], st["avgs"], st["sum"], min(st["pf"], 99.0), st["bars"]))


def _bt_row_short(label, st):
    if not st:
        return "%-9s no trades" % label
    trail = _pct(st, "BE") + _pct(st, "TP2s")
    flip = _pct(st, "FLIP0") + _pct(st, "FLIP1") + _pct(st, "FLIP2")
    return "%-9s n=%d SL%.0f TP1 %.0f TP2 %.0f TP3 %.0f trail%.0f flip%.0f | 1:1 %.0f%% %+.2fR | mgd %+.2fR" % (
        label, st["n"], _pct(st, "SL"), 100.0 * st["tp1"] / st["n"], 100.0 * st["tp2"] / st["n"],
        100.0 * st["tp3"] / st["n"], trail, flip, st["wr11"], st["avg11"], st["avgm"])


def _bt_cnt(counters, tf, model, e, key):
    cn = counters.get(tf, {})
    if e is None:
        return sum(cn.get("%s|%d|%s" % (model, k, key), 0) for k in range(3))
    return cn.get("%s|%d|%s" % (model, e, key), 0)


def _delta(a, b):
    return ("%+.1f%%" % (100.0 * (b - a) / a)) if a else "n/a"


# ============================================================
# RESEARCH HARNESS: features per signal, 3-way time split, filter scan, portfolio, drawdown, locked baseline
# ============================================================
FEATURES = ["atr_pct", "range_atr", "body_ratio", "wick_dir", "wick_opp", "close_pos", "vol_ratio", "trend_dist",
            "ema_slope", "htf_dist", "htf_candle", "prior_ret10", "prior_ret30", "sweep_depth", "signal_move",
            "btc_trend", "btc_mom", "confl", "prev_rel", "bars_since_prev", "cluster"]
FEAT_LOG_ONLY = ["breadth", "hour", "weekday"]          # written to the CSV, not used by the rule scan
SPLIT_DEV, SPLIT_VAL = 0.55, 0.75                        # per timeframe, by calendar time: dev | validation | untouched test
SCAN_MIN_N = 150                                         # min signals kept on dev
SCAN_MIN_KEEP = 0.35                                     # a rule must keep at least 35% of the dev signals
SCAN_DEV_GAIN, SCAN_VAL_GAIN = 0.03, 0.02                # needed 1:1 avg-R gain (kept vs all) on dev and on validation
SCAN_VAL_MIN_N = 100
SCAN_VAL_Z = 2.0                                         # validation gain must also be >= 2 standard errors (guards against lucky rules)
PORT_DEV_MIN, PORT_VAL_MIN = 0.03, 0.02                  # a group enters the setup if it is at least this good on dev AND validation
BT_BASELINE_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "bt_baseline.json")
BT_TF_ORDER = ["5m", "15m", "30m", "1h", "2h", "4h", "1d", "1w"]


def _feat_ctx(D, btc, tfmin):
    c, h, l, v = D["c"], D["h"], D["l"], D["v"]
    ctx = {"D": D, "atr": atr_rma(h, l, c, ATR_LEN), "ema": ema(c, 200), "vavg": sma(v, 20),
           "k": max(3, int(round(4320.0 / tfmin))), "bidx": None}
    if btc and btc.get("t"):
        ctx["bidx"] = {t_: j for j, t_ in enumerate(btc["t"])}
        ctx["bc"], ctx["bema"] = btc["c"], btc["ema"]
    return ctx


def _features(ctx, i, side, t_ms):
    D = ctx["D"]
    o, h, l, c, v = D["o"], D["h"], D["l"], D["c"], D["v"]
    sg = 1.0 if side == "LONG" else -1.0
    a = ctx["atr"][i]
    ok = a == a and a > 0 and c[i] > 0
    f = {k: NAN for k in FEATURES}
    rng = h[i] - l[i]
    if ok:
        f["atr_pct"] = a / c[i] * 100.0
        f["range_atr"] = rng / a
    if rng > 0:
        lw = (min(o[i], c[i]) - l[i]) / rng
        uw = (h[i] - max(o[i], c[i])) / rng
        f["body_ratio"] = abs(c[i] - o[i]) / rng
        f["wick_dir"] = lw if sg > 0 else uw
        f["wick_opp"] = uw if sg > 0 else lw
        f["close_pos"] = (c[i] - l[i]) / rng if sg > 0 else (h[i] - c[i]) / rng
    va = ctx["vavg"][i - 1]
    if va == va and va > 0:
        f["vol_ratio"] = v[i] / va
    e_, e20 = ctx["ema"][i], ctx["ema"][i - 20]
    if ok and e_ == e_:
        f["trend_dist"] = sg * (c[i] - e_) / a
        if e20 == e20:
            f["ema_slope"] = sg * (e_ - e20) / a
    he = D["hEma"][i]
    if ok and he == he:
        f["htf_dist"] = sg * (c[i] - he) / a
    f["htf_candle"] = sg * (1.0 if D["hBull"][i] else -1.0 if D["hBear"][i] else 0.0)
    if ok:
        f["prior_ret10"] = sg * (c[i - 1] - c[i - 11]) / a
        if i >= 31:
            f["prior_ret30"] = sg * (c[i - 1] - c[i - 31]) / a
        f["sweep_depth"] = ((min(l[i - 10:i]) - l[i]) if sg > 0 else (h[i] - max(h[i - 10:i]))) / a
        f["signal_move"] = sg * (c[i] - c[i - 1]) / a
    if ctx["bidx"] is not None:
        bi = ctx["bidx"].get(t_ms)
        if bi is not None:
            be, bc = ctx["bema"][bi], ctx["bc"][bi]
            if be == be and be > 0:
                f["btc_trend"] = sg * (bc - be) / be * 100.0
            k = ctx["k"]
            if bi >= k and ctx["bc"][bi - k] > 0:
                f["btc_mom"] = sg * (bc / ctx["bc"][bi - k] - 1.0) * 100.0
    dt = datetime.fromtimestamp(t_ms / 1000.0, timezone.utc)
    f["hour"], f["weekday"] = float(dt.hour), float(dt.weekday())
    return f


def bt_post_features(trades):
    """Adds the features that need the other signals: confluence, previous signal, cluster size, market flow."""
    fix = [r for r in trades if r[0] == "FIX" and r[20] is not None]
    by_ct = {}
    for r in fix:
        by_ct.setdefault((r[1], r[2]), []).append(r)
    for (tf, coin), g in by_ct.items():
        g.sort(key=lambda r: r[5])
        tf_ms = TF_MIN[tf] * 60000
        engs = {}
        for r in g:
            engs.setdefault((r[5], r[4]), set()).add(r[3])
        prev_t, prev_side = None, None
        idx = 0
        while idx < len(g):
            j = idx
            while j < len(g) and g[j][5] == g[idx][5]:
                j += 1
            for r in g[idx:j]:
                r[20]["confl"] = float(len(engs[(r[5], r[4])]))
                if prev_t is None:
                    r[20]["prev_rel"], r[20]["bars_since_prev"] = 0.0, NAN
                else:
                    r[20]["prev_rel"] = 1.0 if prev_side == r[4] else -1.0
                    r[20]["bars_since_prev"] = (r[5] - prev_t) / float(tf_ms)
            prev_t, prev_side = g[idx][5], g[idx][4]
            idx = j
    by_tf = {}
    for r in fix:
        by_tf.setdefault(r[1], []).append(r)
    for tf, g in by_tf.items():
        tf_ms = TF_MIN[tf] * 60000
        t0 = min(r[5] for r in g)
        ng = int((max(r[5] for r in g) - t0) // tf_ms) + 2
        Lc, Sc = [0] * ng, [0] * ng
        cl = {}
        for r in g:
            k = int((r[5] - t0) // tf_ms)
            cl[(r[5], r[4])] = cl.get((r[5], r[4]), set())
            cl[(r[5], r[4])].add(r[2])
            if r[4] == "LONG":
                Lc[k] += 1
            else:
                Sc[k] += 1
        pl, ps = [0], [0]
        for k in range(ng):
            pl.append(pl[-1] + Lc[k])
            ps.append(ps[-1] + Sc[k])
        N = min(48, max(6, int(round(1440.0 / TF_MIN[tf]))))
        for r in g:
            k = int((r[5] - t0) // tf_ms)
            lo = max(0, k - N)
            L_, S_ = pl[k] - pl[lo], ps[k] - ps[lo]
            sg = 1.0 if r[4] == "LONG" else -1.0
            r[20]["breadth"] = sg * (L_ - S_) / float(L_ + S_) if (L_ + S_) >= 5 else NAN
            r[20]["cluster"] = float(len(cl[(r[5], r[4])]))


def _period_fn(fix_rows):
    bounds = {}
    for tf in {r[1] for r in fix_rows}:
        ts = [r[5] for r in fix_rows if r[1] == tf]
        a, b = min(ts), max(ts)
        bounds[tf] = (a + SPLIT_DEV * (b - a), a + SPLIT_VAL * (b - a))

    def per(r):
        b1, b2 = bounds[r[1]]
        return 0 if r[5] < b1 else (1 if r[5] < b2 else 2)
    return per


def dd_stats(rows):
    eq = peak = dd = 0.0
    for r in sorted((x for x in rows if x[12] != "OPEN"), key=lambda x: x[5]):
        eq += r[16]
        peak = max(peak, eq)
        dd = max(dd, peak - eq)
    return eq, dd


def _pf(rows):
    st = bt_stats(rows)
    if not st:
        return None
    eq, dd = dd_stats(rows)
    st["dd"] = dd
    st["sumR"] = eq
    return st


def _rule_text(rule):
    return "%s %s %.3g" % (rule["feat"], ">=" if rule["dir"] == "ge" else "<", rule["thr"])


def _rule_keep(r, rule):
    x = r[20].get(rule["feat"], NAN) if r[20] else NAN
    if x != x:
        return False
    return x >= rule["thr"] if rule["dir"] == "ge" else x < rule["thr"]


def _mean11(rows):
    return sum(r[18] for r in rows) / len(rows) if rows else NAN


def scan_rules(dev, val, label=""):
    """Single-feature threshold rules chosen on DEV only, then required to hold on VALIDATION. Returns validated rules."""
    if len(dev) < 2 * SCAN_MIN_N or not val:
        return []
    base_dev, base_val = _mean11(dev), _mean11(val)
    out = []
    for f in FEATURES:
        pairs = [(r[20][f], r[18]) for r in dev if r[20] and r[20].get(f, NAN) == r[20].get(f, NAN)]
        n = len(pairs)
        if n < 2 * SCAN_MIN_N:
            continue
        pairs.sort(key=lambda p: p[0])
        vals = [p[0] for p in pairs]
        pref = [0.0]
        for p in pairs:
            pref.append(pref[-1] + p[1])
        tot = pref[-1]
        mean_f = tot / n                                   # baseline on the rows that have this feature
        best = None
        for q in (0.15, 0.25, 0.35, 0.5, 0.65, 0.75, 0.85):
            k = int(q * n)
            if k <= 0 or k >= n:
                continue
            thr = vals[k]
            j = bisect_left(vals, thr)
            for d, kn, ks in (("ge", n - j, tot - pref[j]), ("lt", j, pref[j])):
                if kn < max(SCAN_MIN_N, SCAN_MIN_KEEP * n):
                    continue
                gain = ks / kn - mean_f
                if best is None or gain > best["dev_gain"]:
                    best = {"feat": f, "dir": d, "thr": thr, "dev_n": kn, "dev_avg": ks / kn, "dev_gain": ks / kn - base_dev}
        if not best or best["dev_gain"] < SCAN_DEV_GAIN:
            continue
        kept = [r for r in val if _rule_keep(r, best)]
        if len(kept) < SCAN_VAL_MIN_N:
            continue
        va = _mean11(kept)
        sd = math.sqrt(sum((r[18] - va) ** 2 for r in kept) / max(1, len(kept) - 1))
        z = (va - base_val) / (sd / math.sqrt(len(kept)) + 1e-9)     # how many standard errors the validation gain is worth
        best["val_n"], best["val_avg"], best["val_gain"] = len(kept), va, va - base_val
        if best["val_gain"] >= SCAN_VAL_GAIN and va > 0 and z >= SCAN_VAL_Z:
            out.append(best)
    out.sort(key=lambda r: -min(r["dev_gain"], r["val_gain"]))
    return out


def _grp_line(label, rows_by_p):
    parts = []
    for p, nm in ((0, "dev"), (1, "val"), (2, "TEST")):
        st = bt_stats(rows_by_p[p])
        parts.append("%s n=%d %.0f%% %+.2fR" % (nm, st["n"], st["wr11"], st["avg11"]) if st else "%s -" % nm)
    allr = rows_by_p[0] + rows_by_p[1] + rows_by_p[2]
    st = _pf(allr)
    dd = ("| mgd %+.2fR sum %+.0fR maxDD %.0fR" % (st["avgm"], st["sumR"], st["dd"])) if st else ""
    return "  %-26s %s %s" % (label, " | ".join(parts), dd)


def _period_stats_line(title, rows_by_p):
    parts = []
    for p, nm in ((0, "dev"), (1, "val"), (2, "TEST")):
        st = _pf(rows_by_p[p])
        parts.append(("%s n=%d 1:1 %.0f%% %+.2fR mgd %+.2fR sum %+.0fR DD %.0fR" % (nm, st["n"], st["wr11"], st["avg11"], st["avgm"], st["sumR"], st["dd"])) if st else "%s -" % nm)
    return "  %-22s %s" % (title, " | ".join(parts))


def _rule_row(rl):
    return "    %-34s dev %+.2fR (n=%d, gain %+.2f) | val %+.2fR (n=%d, gain %+.2f)" % (
        _rule_text(rl), rl["dev_avg"], rl["dev_n"], rl["dev_gain"], rl["val_avg"], rl["val_n"], rl["val_gain"])


def _tf_ord(tf):
    return BT_TF_ORDER.index(tf) if tf in BT_TF_ORDER else 99


def load_baseline():
    try:
        with open(BT_BASELINE_FILE) as f:
            return json.load(f)
    except (OSError, ValueError):
        return None


def research_sections(trades):
    full, short = [], []
    fix = [r for r in trades if r[0] == "FIX" and r[20] is not None and r[12] != "OPEN"]
    if not fix:
        return full, short
    per = _period_fn(fix)
    tfs = [tf for tf in BT_TF_ORDER if any(r[1] == tf for r in fix)]
    # ---- locked baseline comparison -------------------------------------------------
    base = load_baseline()
    if base:
        full.append("LOCKED BASELINE (run %s, entry-fix, no fees) vs THIS RUN (same engines, same entry model)" % base.get("_meta", {}).get("date", "?"))
        for tf in tfs:
            b = base.get(tf)
            if not b:
                full.append("  %-4s no locked baseline for this timeframe (this run becomes its baseline)" % tf_label(tf))
                continue
            for e in range(3):
                bb = b.get(ENG_NAMES[e])
                st = bt_stats([r for r in fix if r[1] == tf and r[3] == e])
                if bb and st:
                    full.append("  %-4s %-9s locked n=%d 1:1 %.0f%% %+.2fR mgd %+.2fR | now n=%d 1:1 %.0f%% %+.2fR mgd %+.2fR | diff %+.2fR" % (
                        tf_label(tf), ENG_NAMES[e], bb["n"], bb["wr11"], bb["avg11"], bb["avgm"], st["n"], st["wr11"], st["avg11"], st["avgm"], st["avg11"] - bb["avg11"]))
        full.append("")
    # ---- per frame engine record ------------------------------------------------------
    full.append("ENGINE RECORD PER TIMEFRAME (FIX entry) | periods by time: dev %d%% | validation %d%% | TEST last %d%% (untouched until the final setup)" % (
        SPLIT_DEV * 100, (SPLIT_VAL - SPLIT_DEV) * 100, (1 - SPLIT_VAL) * 100))
    grp = {}
    for r in fix:
        grp.setdefault((r[1], r[3], r[4]), {0: [], 1: [], 2: []})[per(r)].append(r)
    for tf in tfs:
        full.append(" %s" % tf_label(tf))
        for e in range(3):
            for sd in ("LONG", "SHORT"):
                g = grp.get((tf, e, sd))
                if g:
                    full.append(_grp_line("%s %s" % (ENG_NAMES[e], sd), g))
    full.append("")
    # ---- filter scan ------------------------------------------------------------------
    full.append("FILTER SCAN (rule chosen on DEV, must also win on VALIDATION; 1:1 avg R gain vs all signals of the same group)")
    pooled = {}
    for (tf, e, sd), g in grp.items():
        pg = pooled.setdefault((e, sd), {0: [], 1: [], 2: []})
        for p in (0, 1, 2):
            pg[p] += g[p]
    rules_pooled, rules_tf = {}, {}
    for (e, sd), g in sorted(pooled.items()):
        rs = scan_rules(g[0], g[1])
        rules_pooled[(e, sd)] = rs
        full.append(" POOLED all timeframes | %s %s | dev base %+.2fR n=%d | val base %+.2fR n=%d | validated rules: %d" % (
            ENG_NAMES[e], sd, _mean11(g[0]), len(g[0]), _mean11(g[1]), len(g[1]), len(rs)))
        for rl in rs[:3]:
            full.append(_rule_row(rl))
    for (tf, e, sd), g in sorted(grp.items(), key=lambda kv: (_tf_ord(kv[0][0]), kv[0][1], kv[0][2])):
        rs = scan_rules(g[0], g[1])
        rules_tf[(tf, e, sd)] = rs
        if rs:
            full.append(" %s %s %s | dev base %+.2fR n=%d | val base %+.2fR n=%d" % (tf_label(tf), ENG_NAMES[e], sd, _mean11(g[0]), len(g[0]), _mean11(g[1]), len(g[1])))
            for rl in rs[:2]:
                full.append(_rule_row(rl))
    full.append("")
    # ---- setup (portfolio) --------------------------------------------------------------
    chosen = []
    for (tf, e, sd), g in sorted(grp.items(), key=lambda kv: (_tf_ord(kv[0][0]), kv[0][1], kv[0][2])):
        options = [None] + rules_tf.get((tf, e, sd), [])[:3] + rules_pooled.get((e, sd), [])[:3]
        best = None
        for rl in options:
            dv = g[0] if rl is None else [r for r in g[0] if _rule_keep(r, rl)]
            vl = g[1] if rl is None else [r for r in g[1] if _rule_keep(r, rl)]
            if len(dv) < SCAN_MIN_N or len(vl) < SCAN_VAL_MIN_N:
                continue
            da, va = _mean11(dv), _mean11(vl)
            sdv = math.sqrt(sum((r[18] - va) ** 2 for r in vl) / max(1, len(vl) - 1))
            if da < PORT_DEV_MIN or va < PORT_VAL_MIN or va * math.sqrt(len(vl)) / (sdv + 1e-9) < 1.64:
                continue                     # also: validation average must be > 0 by at least 1.64 standard errors
            score = min(da, va)
            if best is None or score > best[0]:
                best = (score, rl)
        if best:
            chosen.append(((tf, e, sd), best[1]))
    full.append("SETUP BUILT FROM DEV+VALIDATION ONLY (group must be >= %+.2fR on dev, >= %+.2fR and statistically > 0 on validation, with its best rule if any)" % (PORT_DEV_MIN, PORT_VAL_MIN))
    short.append("SETUP (chosen on dev+validation, TEST = untouched last %d%%)" % ((1 - SPLIT_VAL) * 100))
    if not chosen:
        full.append("  no engine/timeframe/side group passed both dev and validation - no setup can be recommended from this data")
        short.append("  no group passed dev+validation")
    else:
        for (tf, e, sd), rl in chosen:
            ln = "  %-4s %-9s %-5s rule: %s" % (tf_label(tf), ENG_NAMES[e], sd, _rule_text(rl) if rl else "none (base engine signal)")
            full.append(ln)
            short.append(ln)
        sel = {"dev": [], "val": [], "test": []}
        allb = {"dev": [], "val": [], "test": []}
        nm = ("dev", "val", "test")
        for (tf, e, sd), rl in chosen:
            g = grp[(tf, e, sd)]
            for p in (0, 1, 2):
                sel[nm[p]] += g[p] if rl is None else [r for r in g[p] if _rule_keep(r, rl)]
        for r in fix:
            allb[nm[per(r)]].append(r)
        full.append(" RESULT of the setup vs ALL signals of the bot (same dates, same entry model):")
        short.append(" RESULT (setup vs all bot signals):")
        for p in nm:
            a, b = _pf(sel[p]), _pf(allb[p])
            if a and b:
                ln = "  %-4s setup n=%d 1:1 %.0f%% %+.2fR mgd %+.2fR sum %+.0fR DD %.0fR | all n=%d 1:1 %.0f%% %+.2fR mgd %+.2fR sum %+.0fR DD %.0fR | gain %+.2fR/signal" % (
                    p.upper() if p == "test" else p, a["n"], a["wr11"], a["avg11"], a["avgm"], a["sumR"], a["dd"],
                    b["n"], b["wr11"], b["avg11"], b["avgm"], b["sumR"], b["dd"], a["avg11"] - b["avg11"])
                full.append(ln)
                short.append(ln)
        full.append("  NOTE: only the TEST line is an honest estimate. If it is much worse than dev/val, the setup was overfitted - do not trade it.")
    full.append("")
    return full, short


# ============================================================
# BASE REPORT: PINE vs BOT (entry difference -> engine performance -> long/short ratio -> engine x side matrix)
# ============================================================
PVB_NOMINAL_R, PVB_NOMINAL_WR = 0.03, 2.0      # entry difference is "nominal" when avg 1:1 R differs <= 0.03R and win-rate <= 2 points


def _cell(st):
    if not st:
        return "-"
    return "n=%d %.0f%% %+.2fR mgd %+.2fR DD %.0fR" % (st["n"], st["wr11"], st["avg11"], st["avgm"], st["dd"])


def pine_vs_bot_sections(trades):
    P = [r for r in trades if r[0] == "PINE" and r[12] != "OPEN"]
    B = [r for r in trades if r[0] == "FIX" and r[12] != "OPEN"]
    tfs = [tf for tf in BT_TF_ORDER if any(r[1] == tf for r in B)]
    full, short = [], []

    def sel(rows, tf, e=None, sd=None):
        return [r for r in rows if r[1] == tf and (e is None or r[3] == e) and (sd is None or r[4] == sd)]
    full.append("######## BASE: PINE vs BOT  (read this first, every decision starts here) ########")
    full.append("PINE = indicator exactly as written (entry = previous candle close). BOT = what can really be filled from the alert (entry = signal-candle close, SL/TP re-anchored). Same coins, same candles, no fees.")
    full.append("")
    h1 = "1) ENTRY: Pine entry vs bot entry. gap = R the price had already travelled from Pine EN to the alert price (+ = bot enters later than Pine, - = bot enters at a better price)."
    h1b = "   Verdict NOMINAL if |avg 1:1 R diff| <= %.2fR and |win-rate diff| <= %.0f pts, otherwise ENTRY FIX REQUIRED." % (PVB_NOMINAL_R, PVB_NOMINAL_WR)
    s1 = [h1, h1b]
    for tf in tfs:
        for e in range(3):
            p, b = sel(P, tf, e), sel(B, tf, e)
            sp, sb = bt_stats(p), bt_stats(b)
            if not sp or not sb:
                continue
            gaps = [r[19] for r in p]
            gp = [abs(r[11] - r[6]) / r[6] * 100.0 for r in p if r[6]]
            dwr, dav = sb["wr11"] - sp["wr11"], sb["avg11"] - sp["avg11"]
            verdict = "NOMINAL" if (abs(dav) <= PVB_NOMINAL_R and abs(dwr) <= PVB_NOMINAL_WR) else "FIX REQUIRED"
            s1.append("   %-4s %-9s gap median %+.2fR mean %+.2fR, >0.25R in %.0f%% of signals, %.2f%% of price | 1:1 WR %.0f%% -> %.0f%% (%+.0f) | avg R %+.2f -> %+.2f (%+.2f) | %s" % (
                tf_label(tf), ENG_NAMES[e], _med(gaps), sum(gaps) / len(gaps), 100.0 * sum(1 for g in gaps if abs(g) > 0.25) / len(gaps),
                sum(gp) / max(1, len(gp)), sp["wr11"], sb["wr11"], dwr, sp["avg11"], sb["avg11"], dav, verdict))
    full += s1 + [""]
    short += s1 + [""]
    s2 = ["2) ENGINE PERFORMANCE per timeframe (1:1 win-rate, avg 1:1 R, managed R, max drawdown in R)"]
    for tf in tfs:
        for e in range(3):
            sp, sb = _pf(sel(P, tf, e)), _pf(sel(B, tf, e))
            if sp or sb:
                s2.append("   %-4s %-9s PINE %s | BOT %s" % (tf_label(tf), ENG_NAMES[e], _cell(sp), _cell(sb)))
    full += s2 + [""]
    s3 = ["3) LONG / SHORT RATIO per timeframe (signals sent)"]
    for tf in tfs:
        for e in range(3):
            out = []
            for nm, rows in (("PINE", P), ("BOT", B)):
                g = sel(rows, tf, e)
                lo = sum(1 for r in g if r[4] == "LONG")
                out.append("%s long %d / short %d (%.0f%% long)" % (nm, lo, len(g) - lo, 100.0 * lo / len(g) if g else 0))
            s3.append("   %-4s %-9s %s" % (tf_label(tf), ENG_NAMES[e], " | ".join(out)))
    full += s3 + [""]
    short += s3 + [""]
    s4 = ["4) WHERE EACH ENGINE IS PROFITABLE: timeframe x engine x direction (Pine vs Bot)"]
    for tf in tfs:
        for e in range(3):
            for sd in ("LONG", "SHORT"):
                sp, sb = _pf(sel(P, tf, e, sd)), _pf(sel(B, tf, e, sd))
                if sp or sb:
                    s4.append("   %-4s %-9s %-5s PINE %s | BOT %s%s" % (
                        tf_label(tf), ENG_NAMES[e], sd, _cell(sp), _cell(sb),
                        (" | diff %+.2fR" % (sb["avg11"] - sp["avg11"])) if (sp and sb) else ""))
    full += s4 + [""]
    return full, short


def bt_report(trades, counters, ncoins, fetch_summary=None):
    full = [
        "BACKTEST - ENTRY FIX STUDY | MEXC | %d coins | NO fees / NO slippage | LTF_CONFIRM=%s" % (ncoins, "ON" if BT_LTF_CONFIRM else "OFF"),
        "PINE = old behaviour (entry = previous candle close, signal candle checked for TP/SL, flip exit at previous close).",
        "FIX  = entry/ATR/SL/TP anchored on the SIGNAL candle close, signal candle cannot hit TP/SL, flip exit at the opposite-signal candle close.",
        "Only signals the bot would send (after opposite-block / dedupe / stale rules). One engine's continuation signals while its trade is open are not signals.",
        "Outcome classes (% of signals): SL = stopped before TP1 | flip before TP1 | reach TP1 = the 1:1 target = trail-BE (stopped at entry) + trail-TP2 (stopped at TP1 after TP2) + TP3 + flip after TP1.",
        "1:1 win-rate = TP1 / (TP1 + SL) ; 1:1 avg R = +1 TP1 first, -1 SL first, exit price R if flipped first. managed R = real script management (BE trail, TP2/TP3, flip).",
        "",
    ]
    short = list(full[:3]) + [full[4], full[5], ""]
    fix_rows_all = [r for r in trades if r[0] == "FIX"]
    for tf in BT_TFS:
        trs = [r for r in trades if r[1] == tf]
        if not trs:
            continue
        span = " | %s to %s" % (datetime.fromtimestamp(min(r[5] for r in trs) / 1000, timezone.utc).strftime("%Y-%m-%d"),
                                datetime.fromtimestamp(max(r[5] for r in trs) / 1000, timezone.utc).strftime("%Y-%m-%d"))
        head = "=== %s%s ===" % (tf_label(tf), span)
        full.append(head)
        short.append(head)
        if fetch_summary and tf in fetch_summary:
            fs = fetch_summary[tf]
            full.append("  data: %d coin jobs | %d closed candles fetched | %d coins below %d bars" % (fs["jobs"], fs["bars"], fs["short"], BT_MIN_BARS))
        pa, fa = _bt_cnt(counters, tf, "PINE", None, "sent"), _bt_cnt(counters, tf, "FIX", None, "sent")
        cl = "  SIGNALS SENT: PINE %d -> FIX %d (%s) | skipped PINE: stale %d, opposite %d, dup %d | FIX: stale %d, opposite %d, dup %d" % (
            pa, fa, _delta(pa, fa),
            _bt_cnt(counters, tf, "PINE", None, "stale"), _bt_cnt(counters, tf, "PINE", None, "conflict"), _bt_cnt(counters, tf, "PINE", None, "dup"),
            _bt_cnt(counters, tf, "FIX", None, "stale"), _bt_cnt(counters, tf, "FIX", None, "conflict"), _bt_cnt(counters, tf, "FIX", None, "dup"))
        full.append(cl)
        short.append(cl)
        for e in range(3):
            a_, b_ = _bt_cnt(counters, tf, "PINE", e, "sent"), _bt_cnt(counters, tf, "FIX", e, "sent")
            ln = "    %-9s PINE %d -> FIX %d (%s)" % (ENG_NAMES[e], a_, b_, _delta(a_, b_))
            full.append(ln)
            short.append(ln)
        for model, title in (("FIX", "FIX (entry fixed) <- decision table"), ("PINE", "PINE (old entry) <- reference")):
            sub = [r for r in trs if r[0] == model]
            full.append(" " + title)
            if model == "FIX":
                short.append(" " + title)
            tot = len(sub) or 1
            for e in range(3):
                se = [r for r in sub if r[3] == e]
                full.append(_bt_row(ENG_NAMES[e], bt_stats(se), 100.0 * len(se) / tot))
                if model == "FIX":
                    short.append(_bt_row_short(ENG_NAMES[e], bt_stats(se)))
            full.append(_bt_row("ALL", bt_stats(sub)))
            if model == "FIX":
                short.append(_bt_row_short("ALL", bt_stats(sub)))
                for e in range(3):
                    for sd in ("LONG", "SHORT"):
                        sx = [r for r in sub if r[3] == e and r[4] == sd]
                        if sx:
                            full.append(_bt_row("%s %s" % (ENG_NAMES[e][:4], sd[:1]), bt_stats(sx)))
        full.append("")
        short.append("")
    # ranking of engine x timeframe (FIX) by pure 1:1 average R, with a time-split stability check
    def _rank(keyf, title, min_n=50):
        groups = {}
        for r in fix_rows_all:
            groups.setdefault(keyf(r), []).append(r)
        rk = []
        for k, g in groups.items():
            st = bt_stats(g)
            if not st or st["n"] < min_n:
                continue
            mid = _med([r[5] for r in g])
            h1, h2 = bt_stats([r for r in g if r[5] < mid]), bt_stats([r for r in g if r[5] >= mid])
            rk.append((st["avg11"], k, st, h1, h2))
        rk.sort(key=lambda x: -x[0])
        lines = [title]
        for idx, (_, k, st, h1, h2) in enumerate(rk, 1):
            lines.append("  %2d. %-22s n=%-5d TP1 %.0f%% SL %.0f%% | 1:1 WR %.0f%% avg %+.2fR (1st half %s / 2nd half %s) | managed %+.2fR | sum %+.0fR" % (
                idx, k, st["n"], 100.0 * st["tp1"] / st["n"], _pct(st, "SL"), st["wr11"], st["avg11"],
                ("%+.2f" % h1["avg11"]) if h1 else "-", ("%+.2f" % h2["avg11"]) if h2 else "-", st["avgm"], st["sum"]))
        return lines
    rk1 = _rank(lambda r: "%s %s" % (ENG_NAMES[r[3]], tf_label(r[1])), "RANKING FIX - engine x timeframe (by 1:1 avg R, n>=50)")
    rk2 = _rank(lambda r: "%s %s %s" % (ENG_NAMES[r[3]], tf_label(r[1]), r[4]), "RANKING FIX - engine x timeframe x side (by 1:1 avg R, n>=50)")
    full += rk1 + [""] + rk2 + [""]
    short += rk1 + [""]
    rf, rs_ = research_sections(trades)
    full += rf
    short += rs_
    pv_full, pv_short = pine_vs_bot_sections(trades)
    full[7:7] = pv_full                      # the Pine vs Bot base always comes first, right after the header
    short[6:6] = pv_short
    return full, short


def bt_write_csv(trades, path):
    import csv
    rows = [r for r in trades if r[12] != "OPEN" or r[0] == "FIX"]
    fixr = [r for r in rows if r[0] == "FIX"]
    per = _period_fn(fixr) if fixr else None      # same time cut-offs as the report (computed on the bot rows)
    head = ["model", "tf", "coin", "engine", "side", "candle_open_utc", "EN", "SL", "TP1", "TP2", "TP3", "alert_price", "moved_R", "class", "stage",
            "exit_utc", "bars_held", "R_gross", "R_gross_script_order", "R_1to1", "period"] + FEATURES + FEAT_LOG_ONLY

    def fmt(x):
        return ("%.6g" % x) if isinstance(x, float) else x
    with open(path, "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(head)
        for r in rows:
            ft = r[20] or {}
            row = [r[0], r[1], r[2], ENG_NAMES[r[3]], r[4],
                   datetime.fromtimestamp(r[5] / 1000, timezone.utc).strftime("%Y-%m-%d %H:%M"),
                   r[6], r[7], r[8], r[9], r[10], r[11], r[19], r[12], r[13],
                   datetime.fromtimestamp(r[14] / 1000, timezone.utc).strftime("%Y-%m-%d %H:%M"),
                   r[15], r[16], r[17], r[18], ("dev", "val", "test")[per(r)]] + [ft.get(k, NAN) for k in FEATURES + FEAT_LOG_ONLY]
            w.writerow([fmt(x) for x in row])


def run_backtest():
    invalid = [tf for tf in BT_TFS if tf not in BT_CAPS]
    if invalid:
        raise SystemExit("Unsupported BT_TFS: %s" % ", ".join(invalid))
    if DATA_SOURCE != "mexc":
        print("ERROR: the backtest needs DATA_SOURCE=mexc")
        sys.exit(1)
    now_ts = time.time()
    syms = get_symbols()
    if not syms:
        print("symbol list failed: %s" % LAST_ERR[0])
        sys.exit(1)
    tk = mexc_get("/api/v1/contract/ticker")
    vol = {}
    for t_ in (tk.get("data") if isinstance(tk, dict) else None) or []:
        try:
            vol[str(t_["symbol"])] = float(t_.get("amount24") or 0)
        except (KeyError, ValueError, TypeError):
            pass
    coins = sorted(syms, key=lambda x: -vol.get(x, 0))
    if BT_COINS > 0:
        coins = coins[:BT_COINS]
    print("backtest: %d coins, timeframes %s, entry-fix study (no fees), ltf_confirm=%s" % (
        len(coins), ",".join(BT_TFS), BT_LTF_CONFIRM))
    # HTF (4h) history must reach as far back as the deepest timeframe, otherwise Sniper/Momentum (which need HTF data) silently stop firing on older candles
    htf_days = max([BT_CAPS[tf] for tf in BT_TFS if tf in BT_CAPS] + [400]) + 60
    from concurrent.futures import ProcessPoolExecutor
    trades, counters = [], {}
    pending = []
    fetch_summary = {tf: {"jobs": 0, "bars": 0, "short": 0} for tf in BT_TFS}
    t0 = time.time()
    return_counts = []
    fu_tf = {}
    fu_info = {}
    needed_subs = sorted({s for tf in BT_TFS for s in LTF_MOM_MAP.get(tf, ())}) if BT_LTF_CONFIRM else []
    btc_by_tf = {}
    btc_sym = next((x for x in syms if str(syms[x]["name"]).upper().startswith("BTCUSDT")), None)
    if btc_sym:
        for tf in BT_TFS:
            try:
                br = fetch_hist(btc_sym, tf, BT_CAPS[tf], now_ts)
                if len(br) > 250:
                    bc = [float(x[4]) for x in br]
                    btc_by_tf[tf] = {"t": [int(x[0]) for x in br], "c": bc, "ema": ema(bc, 200)}
            except Exception as err:
                print("BTC context for %s failed: %s" % (tf, err))
    print("BTC regime context: %s" % (",".join(btc_by_tf) or "none (btc features will be empty)"))

    def harvest(block):
        for fu in list(pending):
            if block or fu.done():
                pending.remove(fu)
                try:
                    tr, cn = fu.result()
                except Exception as err:
                    info = fu_info.get(fu, ("?", fu_tf.get(fu, "?")))
                    print("worker error (%s %s): %s" % (info[0], info[1], err))
                    continue
                trades.extend(tr)
                return_counts.append((fu_tf[fu], cn))

    with ProcessPoolExecutor(max_workers=max(1, min(4, os.cpu_count() or 1))) as ex:
        for idx, sym in enumerate(coins):
            htf = fetch_hist(sym, "4h", htf_days, now_ts)
            if len(htf) < 100:
                continue
            sub_map = {}
            if BT_LTF_CONFIRM and needed_subs:
                max_days = max(BT_CAPS.get(tf, 365) for tf in BT_TFS)
                s_start = int(now_ts) - int(max_days * 86400)
                for s_tf in needed_subs:
                    sub_map[s_tf] = fetch_sub_tf_rows(sym, s_tf, s_start, int(now_ts))
            for tf in BT_TFS:
                rows = fetch_hist(sym, tf, BT_CAPS[tf], now_ts)
                fetch_summary[tf]["bars"] += len(rows)
                if len(rows) < BT_MIN_BARS:
                    fetch_summary[tf]["short"] += 1
                    continue
                fetch_summary[tf]["jobs"] += 1
                fu = ex.submit(bt_compute, (sym, syms[sym]["name"], tf, rows, htf, sub_map, btc_by_tf.get(tf)))
                fu_tf[fu] = tf
                fu_info[fu] = (sym, tf)
                pending.append(fu)
            if idx % 10 == 9:
                print("  fetched %d/%d coins (%d s)" % (idx + 1, len(coins), time.time() - t0))
            harvest(False)
        harvest(True)
    for tf, cn in return_counts:
        agg = counters.setdefault(tf, {})
        for k, v in cn.items():
            agg[k] = agg.get(k, 0) + v
    print("backtest finished in %d s | %d alert signals" % (time.time() - t0, len(trades)))
    for tf in BT_TFS:
        fs = fetch_summary[tf]
        print("  %s data: %d coin jobs | %d closed candles fetched | %d coins below %d bars" %
              (tf_label(tf), fs["jobs"], fs["bars"], fs["short"], BT_MIN_BARS))
    bt_post_features(trades)
    lines, tg_lines = bt_report(trades, counters, len(coins), fetch_summary)
    text = "\n".join(lines)
    print("\n" + text)
    try:
        with open(os.path.join(BT_OUT_DIR, "bt_report.txt"), "w") as f:
            f.write(text)
        bt_write_csv(trades, os.path.join(BT_OUT_DIR, "bt_trades.csv"))
        print("saved bt_report.txt and bt_trades.csv")
    except Exception as err:
        print("could not save files:", err)
    chunk = ""
    for ln in tg_lines:          # Telegram gets the short decision table; the full report + CSV are in the run artifact
        if len(chunk) + len(ln) > 3500:
            tg_send(chunk)
            chunk = ""
        chunk += ln + "\n"
    if chunk.strip():
        tg_send(chunk)

# ============================================================
# BACKTEST #2: EXIT STRATEGY COMPARISON (FIX entry only, same signal universe as Backtest #1)
# ============================================================
EX_TFS = [x.strip().lower() for x in os.environ.get("EX_TFS", "5m,15m,30m,1h,2h,4h,1d,1w").split(",") if x.strip()]
EX_OUT_DIR = os.environ.get("EX_OUT_DIR", BT_OUT_DIR)
EX_STRATS = ("A", "B", "C", "D")
EX_NAMES = {"A": "TP1-only", "B": "TP2-only", "C": "TP3-only", "D": "Managed"}
EX_BASE = {"A": 17, "B": 21, "C": 25, "D": 29}
# row layout: 0 tf | 1 coin | 2 engine | 3 side | 4 t_open_ms | 5 entry | 6 SL | 7 TP1 | 8 TP2 | 9 TP3 | 10 risk % of price | 11 flip_ms (0 = none)
#  12 reach (0-3, reference path) | 13 reference end (SL/TP3/FLIP/OPEN) | 14 amb1 | 15 amb2 | 16 amb3 (SL candle also touched TP1/TP2/TP3)
#  A 17-20 | B 21-24 | C 25-28 : kind (SL/TP/FLIP/OPEN), exit_ms, bars, realized R
#  D 29-34 : class (SL/BE/TP2s/TP3/FLIP/OPEN), exit_ms, bars, R of the final exit, stage, R with equal thirds


def exit_study_outcomes(D, i, side, ep, sl, t1, t2, t3, kill):
    """Four independent exits on ONE signal. A/B/C are separate state machines (each ignores the lower targets); the reference path only records
    how far price went before the ORIGINAL stop / flip. Inside one candle the stop is always checked BEFORE any target (conservative)."""
    h, l, c = D["h"], D["l"], D["c"]
    n = len(c)
    long_ = side == "LONG"
    sg = 1.0 if long_ else -1.0
    risk = abs(ep - sl)
    horizon = min(kill, n - 1) if kill is not None else n - 1
    tgt = {"A": t1, "B": t2, "C": t3}
    res = {"A": None, "B": None, "C": None}
    reach, ref_end = 0, None
    amb = [0, 0, 0]
    for j in range(i + 1, horizon + 1):
        hi, lo = h[j], l[j]
        sl_hit = (lo <= sl) if long_ else (hi >= sl)
        for k in ("A", "B", "C"):
            if res[k] is None:
                if sl_hit:
                    res[k] = ("SL", j, -1.0)
                elif (hi >= tgt[k]) if long_ else (lo <= tgt[k]):
                    res[k] = ("TP", j, sg * (tgt[k] - ep) / risk)
        if ref_end is None:
            if sl_hit:
                ref_end = "SL"
                for q, tq in enumerate((t1, t2, t3)):
                    if reach < q + 1 and ((hi >= tq) if long_ else (lo <= tq)):
                        amb[q] = 1
            else:
                if reach < 1 and ((hi >= t1) if long_ else (lo <= t1)):
                    reach = 1
                if reach < 2 and ((hi >= t2) if long_ else (lo <= t2)):
                    reach = 2
                if reach < 3 and ((hi >= t3) if long_ else (lo <= t3)):
                    reach = 3
                    ref_end = "TP3"
        if ref_end is not None and all(res[k] is not None for k in res):
            break
    for k in res:
        if res[k] is None:
            if kill is not None:
                res[k] = ("FLIP", horizon, sg * (c[horizon] - ep) / risk)
            else:
                res[k] = ("OPEN", n - 1, 0.0)
    if ref_end is None:
        ref_end = "FLIP" if kill is not None else "OPEN"
    return res, reach, ref_end, amb


def _ex_row(tf, coin, e, i, D):
    side, ep, sl, t1, t2, t3, kill = e[3], e[4], e[5], e[6], e[7], e[8], e[12]
    t = D["t"]
    res, reach, ref_end, amb = exit_study_outcomes(D, i, side, ep, sl, t1, t2, t3, kill)
    mg = trade_outcome(D, i, side, ep, sl, t1, t2, t3, ep, kill, "strict", True)
    if mg is None:
        return None
    cls, stage, j, Rm, thirds = mg
    row = [tf, coin, e[1], side, t[i], ep, sl, t1, t2, t3, abs(ep - sl) / ep * 100.0, t[kill] if kill is not None else 0,
           reach, ref_end, amb[0], amb[1], amb[2]]
    for k in ("A", "B", "C"):
        kind, jj, R_ = res[k]
        row += [kind, t[jj], jj - i, R_]
    row += [cls, t[j], j - i, Rm if cls != "OPEN" else 0.0, stage, thirds]
    return tuple(row)


def ex_compute(args):
    sym, name, tf, rows, htf_rows = args[:5]
    tfmin = TF_MIN[tf]
    tf_ms = tfmin * 60000
    D = {"t": [int(r[0]) for r in rows], "o": [r[1] for r in rows], "h": [r[2] for r in rows],
         "l": [r[3] for r in rows], "c": [r[4] for r in rows], "v": [r[5] for r in rows]}
    H = build_htf_full(htf_rows)
    D["hEma"], D["hVol"], D["hAvg"], D["hBull"], D["hBear"] = align_htf(D["t"], tf_ms, H)
    cnt, out = {}, []
    for i, e in _kept_events("FIX", D, tfmin, tf, {}, cnt):          # the very same signal universe as Backtest #1 (FIX model)
        r = _ex_row(tf, name, e, i, D)
        if r is None:
            _inc(cnt, "FIX|%d|invalid" % e[1])
            continue
        _inc(cnt, "FIX|%d|sent" % e[1])
        out.append(r)
    return out, cnt


def _ex_complete(r):
    return r[17] != "OPEN" and r[21] != "OPEN" and r[25] != "OPEN" and r[29] != "OPEN"


def _ex_period_fn(rows):
    bounds = {}
    for tf in {r[0] for r in rows}:
        ts = [r[4] for r in rows if r[0] == tf]
        a, b = min(ts), max(ts)
        bounds[tf] = (a + SPLIT_DEV * (b - a), a + SPLIT_VAL * (b - a))

    def per(r):
        b1, b2 = bounds[r[0]]
        return 0 if r[4] < b1 else (1 if r[4] < b2 else 2)
    return per


def _ex_dd(rows, s):
    b = EX_BASE[s]
    eq = peak = dd = 0.0
    for r in sorted(rows, key=lambda x: x[4]):
        eq += r[b + 3]
        peak = max(peak, eq)
        dd = max(dd, peak - eq)
    return dd


def ex_stats(rows, s):
    n = len(rows)
    if n == 0:
        return None
    b = EX_BASE[s]
    kinds = [r[b] for r in rows]
    Rs = [r[b + 3] for r in rows]
    sl = kinds.count("SL")
    flip_R = [r[b + 3] for r in rows if r[b] == "FLIP"]
    tp1_first = sum(1 for r in rows if r[12] >= 1)
    sl_first = sum(1 for r in rows if r[12] == 0 and r[13] == "SL")
    flip0 = sum(1 for r in rows if r[12] == 0 and r[13] == "FLIP")
    srt = sorted(rows, key=lambda x: x[4])
    half = len(srt) // 2
    h1 = [x[b + 3] for x in srt[:half]]
    h2 = [x[b + 3] for x in srt[half:]]
    return {
        "n": n, "sl": 100.0 * sl / n,
        "tp": 100.0 * (kinds.count("TP") if s != "D" else kinds.count("TP3")) / n,
        "trail": (100.0 * (kinds.count("BE") + kinds.count("TP2s")) / n) if s == "D" else 0.0,
        "flip": 100.0 * len(flip_R) / n, "flip_avg": (sum(flip_R) / len(flip_R)) if flip_R else float("nan"),
        "r1": 100.0 * sum(1 for r in rows if r[12] >= 1) / n, "r2": 100.0 * sum(1 for r in rows if r[12] >= 2) / n,
        "r3": 100.0 * sum(1 for r in rows if r[12] >= 3) / n,
        "wr11": (100.0 * tp1_first / (tp1_first + sl_first)) if (tp1_first + sl_first) else float("nan"),
        "flip0": 100.0 * flip0 / n, "win": 100.0 * sum(1 for x in Rs if x > 0) / n,
        "avg": sum(Rs) / n, "sum": sum(Rs), "dd": _ex_dd(rows, s),
        "h1": (sum(h1) / len(h1)) if h1 else float("nan"), "h2": (sum(h2) / len(h2)) if h2 else float("nan"),
    }


def _ex_paired(rows, s1, s2):
    b1, b2 = EX_BASE[s1] + 3, EX_BASE[s2] + 3
    d = [r[b1] - r[b2] for r in rows]
    n = len(d)
    if n < 30:
        return float("nan"), float("nan")
    m = sum(d) / n
    sd = math.sqrt(sum((x - m) ** 2 for x in d) / (n - 1))
    return m, (m / (sd / math.sqrt(n))) if sd > 0 else float("nan")


def _ex_line(eng, tf, s, st, test_avg):
    if not st:
        return "  %-8s %-3s %s:%-8s no signals" % (eng, tf, s, EX_NAMES[s])
    tpn = "TP%s" % {"A": "1", "B": "2", "C": "3", "D": "3"}[s]
    trail = (" trail %2.0f%%" % st["trail"]) if s == "D" else ""
    return ("  %-8s %-3s %s:%-8s n=%-5d | exits: SL %2.0f%% %s %2.0f%%%s flip %2.0f%% (flip avgR %+.2f) | reach(ref): TP1 %2.0f%% TP2 %2.0f%% TP3 %2.0f%% | 1:1 WR %2.0f%% (flip-first %2.0f%% excl.) | win(R>0) %2.0f%% | avgR %+.3f sumR %+6.0f DD %5.0f | 1stH %+.3f 2ndH %+.3f | TEST %s" % (
        eng, tf, s, EX_NAMES[s], st["n"], st["sl"], tpn, st["tp"], trail, st["flip"], st["flip_avg"] if st["flip_avg"] == st["flip_avg"] else 0.0,
        st["r1"], st["r2"], st["r3"], st["wr11"], st["flip0"], st["win"], st["avg"], st["sum"], st["dd"], st["h1"], st["h2"],
        ("%+.3f" % test_avg) if test_avg == test_avg else "n/a"))


def ex_validate(sig, counters, fetch_summary, tfs):
    L = ["VALIDATION (done before any result is shown)"]
    n = len(sig)
    comp = [r for r in sig if _ex_complete(r)]
    L.append(" V1 one signal universe: %d FIX signal IDs; every signal row carries ONE entry/ATR/SL/TP1-3 set that all four exits read. Signals closed under all four exits (used for every table): %d. Excluded because at least one exit was still open at the end of the data: %d." % (n, len(comp), n - len(comp)))
    for s in EX_STRATS:
        b = EX_BASE[s]
        L.append("    %s %-8s still open: %d" % (s, EX_NAMES[s], sum(1 for r in sig if r[b] == "OPEN")))
    viol = 0
    for r in sig:
        if r[17] == "OPEN" or r[21] == "OPEN" or r[25] == "OPEN":
            continue
        if (r[17] == "TP") != (r[12] >= 1) or (r[21] == "TP") != (r[12] >= 2) or (r[25] == "TP") != (r[12] == 3):
            viol += 1
        for q, bb in ((1, 17), (2, 21), (3, 25)):
            if r[bb] == "SL" and (r[13] != "SL" or r[12] >= q):
                viol += 1
    tpa = sum(1 for r in sig if r[17] == "TP")
    tpb = sum(1 for r in sig if r[21] == "TP")
    tpc = sum(1 for r in sig if r[25] == "TP")
    L.append(" V2 independent state machines agree with the reference path on every signal: %d violations (must be 0). Target exits A(TP1) %d >= B(TP2) %d >= C(TP3) %d: %s" % (
        viol, tpa, tpb, tpc, "OK" if tpa >= tpb >= tpc else "FAIL"))
    early = sum(1 for r in sig if r[21] == "TP" and abs(abs(r[8] - r[5]) / abs(r[5] - r[6]) - r[24]) > 1e-6) \
        + sum(1 for r in sig if r[25] == "TP" and abs(abs(r[9] - r[5]) / abs(r[5] - r[6]) - r[28]) > 1e-6)
    L.append(" V3 TP2-only / TP3-only exits only at their own target (realized R equals the TP2 / TP3 distance): %d violations (must be 0)." % early)
    flipbad = 0
    for r in sig:
        for s in "ABC":
            b = EX_BASE[s]
            if r[b] == "FLIP" and r[b + 1] != r[11]:
                flipbad += 1
        if r[29] == "FLIP" and r[30] != r[11]:
            flipbad += 1
    L.append(" V4 flip handling: every FLIP exit happens at the close of the same opposite-signal candle for all four exits: %d violations (must be 0)." % flipbad)
    a1, a2, a3 = (sum(r[14] for r in sig), sum(r[15] for r in sig), sum(r[16] for r in sig))
    L.append(" V5 intrabar order: stop is ALWAYS checked before targets inside one candle (same rule for all four exits). Signals stopped on a candle that ALSO touched TP1: %d (%.2f%%), TP2: %d (%.2f%%), TP3: %d (%.2f%%). Their true order cannot be known without lower-timeframe data; they are all counted as SL (conservative)." % (
        a1, 100.0 * a1 / max(1, n), a2, 100.0 * a2 / max(1, n), a3, 100.0 * a3 / max(1, n)))
    L.append(" V6 data exclusions per timeframe (coin jobs skipped for too little history / signals with invalid risk):")
    for tf in tfs:
        fs = (fetch_summary or {}).get(tf, {"jobs": 0, "short": 0})
        inv = sum(v for k, v in counters.get(tf, {}).items() if k.endswith("|invalid"))
        L.append("    %-3s coin jobs %d | skipped (history < %d bars) %d | invalid-risk signals %d" % (tf_label(tf), fs["jobs"], BT_MIN_BARS, fs["short"], inv))
    L.append(" V7 Managed (D) is the unchanged script management (strict order): TP1 -> stop to entry -> TP2 -> stop to TP1 -> TP3, the full position follows the stop; its R is the R of the FINAL exit. 'R thirds' (1/3 closed at each target) is stored in the trades CSV only.")
    L.append(" V8 open trades are excluded for all four exits at once, so n is identical across the four exits in every table.")
    L.append("")
    return L


def ex_report(sig, counters, ncoins, fetch_summary):
    rows_all = [r for r in sig if _ex_complete(r)]
    per = _ex_period_fn(sig) if sig else None
    tfs = [tf for tf in BT_TF_ORDER if any(r[0] == tf for r in sig)]
    main_tfs = [tf for tf in tfs if tf != "1w"]
    full = [
        "BACKTEST #2 - EXIT STRATEGY COMPARISON | MEXC | %d coins | FIX entry only | NO fees / NO slippage | LTF_CONFIRM=OFF | no filters, no tuning" % ncoins,
        "Entry = signal candle CLOSE; SL/TP1-3 and ATR anchored there; the signal candle is not checked; flip = close of the opposite-signal candle.",
        "A TP1-only | B TP2-only | C TP3-only | D Managed (TP1 -> BE -> TP2 -> TP3, unchanged). All four read the SAME signal rows. R = realized R of the full position.",
        "reach(ref) = share of signals whose price touched TP1/TP2/TP3 BEFORE the original stop or flip (same number for all four exits - it describes the signal, not the exit). Exit % describe what really closed the trade.",
        "1:1 WR = TP1 / (TP1 + SL), trades that flip before reaching TP1 or SL are excluded from this ratio and shown as 'flip-first %'. win(R>0) = share of trades with positive realized R.",
        "Periods are chronological per timeframe: dev %d%% | validation %d%% | TEST last %d%% (nothing is selected or tuned on TEST; TEST is only displayed)." % (SPLIT_DEV * 100, (SPLIT_VAL - SPLIT_DEV) * 100, (1 - SPLIT_VAL) * 100),
        "",
    ]
    short = list(full[:3]) + [""]
    full += ex_validate(sig, counters, fetch_summary, tfs)
    short += ex_validate(sig, counters, fetch_summary, tfs)[:7] + [""]
    grp = {}
    for r in rows_all:
        grp.setdefault((r[0], r[2]), {0: [], 1: [], 2: []})[per(r)].append(r)
    nm = ("DEV", "VALIDATION", "TEST")
    for scope, tflist in (("1H-class and below + 4H + 1D (main timeframes)", main_tfs), ("1W (reported separately, small sample)", [t for t in tfs if t == "1w"])):
        if not tflist:
            continue
        full.append("######## %s ########" % scope)
        for p in (0, 1, 2):
            full.append("==== %s ====" % nm[p])
            for tf in tflist:
                for e in range(3):
                    g = grp.get((tf, e))
                    if not g:
                        continue
                    tst = g[2]
                    for s in EX_STRATS:
                        st = ex_stats(g[p], s)
                        ta = ex_stats(tst, s)
                        full.append(_ex_line(ENG_NAMES[e], tf_label(tf), s, st, ta["avg"] if ta else float("nan")))
            full.append("")
    # ---- ranking (TEST) -------------------------------------------------------------------
    full.append("######## RANKING of the four exits per engine x timeframe (primary: TEST avg realized R; DD and n alongside; dev/val shown only to check stability) ########")
    short.append("RANKING by TEST avg R (best -> worst) | n | DD | dev avg | val avg")
    best_cnt = {e: {s: 0 for s in EX_STRATS} for e in range(3)}
    for tf in tfs:
        for e in range(3):
            g = grp.get((tf, e))
            if not g or len(g[2]) < 30:
                continue
            cells = []
            for s in EX_STRATS:
                st, dv, vl = ex_stats(g[2], s), ex_stats(g[0], s), ex_stats(g[1], s)
                cells.append((st["avg"], s, st, dv, vl))
            cells.sort(key=lambda x: -x[0])
            best_cnt[e][cells[0][1]] += (1 if tf != "1w" else 0)
            m, z = _ex_paired(g[2], cells[0][1], cells[1][1])
            parts = ["%d) %s %s %+.3f (n=%d DD %.0f | dev %+.3f val %+.3f)" % (k + 1, c[1], EX_NAMES[c[1]], c[0], c[2]["n"], c[2]["dd"],
                                                                         c[3]["avg"] if c[3] else float("nan"), c[4]["avg"] if c[4] else float("nan")) for k, c in enumerate(cells)]
            ln = "  %-8s %-3s | %s | #1 vs #2 paired diff %+.3fR (z %.1f)" % (ENG_NAMES[e], tf_label(tf), " ; ".join(parts), m, z)
            full.append(ln)
            short.append("%-8s %-3s %s" % (ENG_NAMES[e], tf_label(tf), " > ".join("%s %+.3f" % (c[1], c[0]) for c in cells)))
    full.append("")
    short.append("")
    # ---- conclusions ---------------------------------------------------------------------
    full.append("######## OVERALL CONCLUSION (computed from the tables above; z = paired t-stat over identical signals and IGNORES time clustering, so treat |z| < 3 as weak evidence) ########")
    short.append("CONCLUSION")
    for e in range(3):
        pool = {0: [], 1: [], 2: []}
        for tf in main_tfs:
            g = grp.get((tf, e))
            if g:
                for p in (0, 1, 2):
                    pool[p] += g[p]
        if not pool[2]:
            continue
        sc = {s: (ex_stats(pool[2], s), ex_stats(pool[0] + pool[1], s)) for s in EX_STRATS}
        order = sorted(EX_STRATS, key=lambda s: -sc[s][0]["avg"])
        bst = order[0]
        m, z = _ex_paired(pool[2], bst, order[1])
        ln = " %s (main timeframes pooled): TEST avgR  %s | dev+val avgR  %s -> best on TEST: %s %s (margin over #2 %+.3fR, z %.1f); #1 on the most timeframes: %s" % (
            ENG_NAMES[e], "  ".join("%s %+.3f" % (s, sc[s][0]["avg"]) for s in EX_STRATS),
            "  ".join("%s %+.3f" % (s, sc[s][1]["avg"]) for s in EX_STRATS), bst, EX_NAMES[bst], m, z,
            max(best_cnt[e], key=lambda s: best_cnt[e][s]))
        full.append(ln)
        short.append(ln)
        if e == 1:
            wins = 0
            tot = 0
            det = []
            for tf in main_tfs:
                g = grp.get((tf, e))
                if g and len(g[2]) >= 30:
                    d, zz = _ex_paired(g[2], "A", "D")
                    tot += 1
                    wins += 1 if d > 0 else 0
                    det.append("%s %+.3f(z%.1f)" % (tf_label(tf), d, zz))
            dp, zp = _ex_paired(pool[2], "A", "D")
            dv_, zv = _ex_paired(pool[0] + pool[1], "A", "D")
            ln = " Elite: TP1-only minus Managed, paired avg R on TEST per timeframe: %s | pooled TEST %+.3fR (z %.1f), pooled dev+val %+.3fR (z %.1f) | TP1-only better on TEST in %d of %d timeframes" % (
                "  ".join(det), dp, zp, dv_, zv, wins, tot)
            full.append(ln)
            short.append(ln)
    full.append(" Same exit for all timeframes? best exit on TEST per timeframe (A TP1-only, B TP2-only, C TP3-only, D Managed):")
    for e in range(3):
        row, rowdv = [], []
        for tf in main_tfs:
            g = grp.get((tf, e))
            if g and len(g[2]) >= 30:
                row.append("%s:%s" % (tf_label(tf), max(EX_STRATS, key=lambda s: ex_stats(g[2], s)["avg"])))
                rowdv.append("%s:%s" % (tf_label(tf), max(EX_STRATS, key=lambda s: ex_stats(g[0] + g[1], s)["avg"])))
        full.append("   %-8s TEST %s | dev+val %s" % (ENG_NAMES[e], " ".join(row), " ".join(rowdv)))
    full.append(" Remember: every figure is gross (no fees, no slippage) and each timeframe is one market period; an exit that wins on TEST but loses on dev and validation is noise, not a rule.")
    return full, short


def ex_write_csv(sig, out_dir):
    import csv
    per = _ex_period_fn(sig) if sig else None
    fmt = lambda x: ("%.6g" % x) if isinstance(x, float) else x
    ts = lambda ms: datetime.fromtimestamp(ms / 1000, timezone.utc).strftime("%Y-%m-%d %H:%M") if ms else ""
    sid = lambda r: "%s|%s|%s|%s|%s" % (r[0], r[1], ENG_NAMES[r[2]], r[3], datetime.fromtimestamp(r[4] / 1000, timezone.utc).strftime("%Y%m%d%H%M"))
    with open(os.path.join(out_dir, "ex_signals.csv"), "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["signal_id", "tf", "coin", "engine", "side", "candle_open_utc", "entry", "SL", "TP1", "TP2", "TP3", "risk_pct", "flip_utc",
                    "reach_ref", "ref_end", "stop_candle_touched_TP1", "stop_candle_touched_TP2", "stop_candle_touched_TP3", "period", "closed_under_all_four"])
        for r in sig:
            w.writerow([fmt(x) for x in [sid(r), r[0], r[1], ENG_NAMES[r[2]], r[3], ts(r[4]), r[5], r[6], r[7], r[8], r[9], r[10], ts(r[11]),
                                         r[12], r[13], r[14], r[15], r[16], ("dev", "val", "test")[per(r)], int(_ex_complete(r))]])
    with open(os.path.join(out_dir, "ex_trades.csv"), "w", newline="") as f:
        w = csv.writer(f)
        head = ["signal_id", "tf", "coin", "engine", "side", "period"]
        for s in "ABC":
            head += ["%s_exit" % s, "%s_exit_utc" % s, "%s_bars" % s, "%s_R" % s]
        head += ["D_class", "D_exit_utc", "D_bars", "D_R", "D_stage", "D_R_thirds"]
        w.writerow(head)
        for r in sig:
            row = [sid(r), r[0], r[1], ENG_NAMES[r[2]], r[3], ("dev", "val", "test")[per(r)]]
            for s in "ABC":
                b = EX_BASE[s]
                row += [r[b], ts(r[b + 1]), r[b + 2], r[b + 3]]
            row += [r[29], ts(r[30]), r[31], r[32], r[33], r[34]]
            w.writerow([fmt(x) for x in row])


def run_exits():
    invalid = [tf for tf in EX_TFS if tf not in BT_CAPS]
    if invalid:
        raise SystemExit("Unsupported EX_TFS: %s" % ", ".join(invalid))
    if DATA_SOURCE != "mexc":
        print("ERROR: the exit study needs DATA_SOURCE=mexc")
        sys.exit(1)
    now_ts = time.time()
    syms = get_symbols()
    if not syms:
        print("symbol list failed: %s" % LAST_ERR[0])
        sys.exit(1)
    tk = mexc_get("/api/v1/contract/ticker")
    vol = {}
    for t_ in (tk.get("data") if isinstance(tk, dict) else None) or []:
        try:
            vol[str(t_["symbol"])] = float(t_.get("amount24") or 0)
        except (KeyError, ValueError, TypeError):
            pass
    coins = sorted(syms, key=lambda x: -vol.get(x, 0))
    if BT_COINS > 0:
        coins = coins[:BT_COINS]
    print("exit study: %d coins, timeframes %s, FIX entry only, no fees" % (len(coins), ",".join(EX_TFS)))
    htf_days = max([BT_CAPS[tf] for tf in EX_TFS] + [400]) + 60
    from concurrent.futures import ProcessPoolExecutor
    sig, counters, pending = [], {}, []
    fetch_summary = {tf: {"jobs": 0, "bars": 0, "short": 0} for tf in EX_TFS}
    fu_tf, fu_info, return_counts = {}, {}, []
    t0 = time.time()

    def harvest(block):
        for fu in list(pending):
            if block or fu.done():
                pending.remove(fu)
                try:
                    tr, cn = fu.result()
                except Exception as err:
                    info = fu_info.get(fu, ("?", fu_tf.get(fu, "?")))
                    print("worker error (%s %s): %s" % (info[0], info[1], err))
                    continue
                sig.extend(tr)
                return_counts.append((fu_tf[fu], cn))

    with ProcessPoolExecutor(max_workers=max(1, min(4, os.cpu_count() or 1))) as ex:
        for idx, sym in enumerate(coins):
            htf = fetch_hist(sym, "4h", htf_days, now_ts)
            if len(htf) < 100:
                continue
            for tf in EX_TFS:
                rows = fetch_hist(sym, tf, BT_CAPS[tf], now_ts)
                fetch_summary[tf]["bars"] += len(rows)
                if len(rows) < BT_MIN_BARS:
                    fetch_summary[tf]["short"] += 1
                    continue
                fetch_summary[tf]["jobs"] += 1
                fu = ex.submit(ex_compute, (sym, syms[sym]["name"], tf, rows, htf))
                fu_tf[fu] = tf
                fu_info[fu] = (sym, tf)
                pending.append(fu)
            if idx % 10 == 9:
                print("  fetched %d/%d coins (%d s)" % (idx + 1, len(coins), time.time() - t0))
            harvest(False)
        harvest(True)
    for tf, cn in return_counts:
        agg = counters.setdefault(tf, {})
        for k, v in cn.items():
            agg[k] = agg.get(k, 0) + v
    print("exit study finished in %d s | %d signals" % (time.time() - t0, len(sig)))
    full, short = ex_report(sig, counters, len(coins), fetch_summary)
    text = "\n".join(full)
    print("\n" + text[:6000] + "\n... (full report in ex_report.txt)")
    try:
        with open(os.path.join(EX_OUT_DIR, "ex_report.txt"), "w") as f:
            f.write(text)
        ex_write_csv(sig, EX_OUT_DIR)
        print("saved ex_report.txt, ex_signals.csv, ex_trades.csv")
    except Exception as err:
        print("could not save files:", err)
    chunk = ""
    for ln in short:
        if len(chunk) + len(ln) > 3500:
            tg_send(chunk)
            chunk = ""
        chunk += ln + "\n"
    if chunk.strip():
        tg_send(chunk)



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
    elif a and a[0] == "--exits":
        run_exits()
    elif a and a[0] == "--check" and len(a) >= 3:
        check(a[1].upper(), a[2].lower())
    elif a and a[0] == "--once":
        run_forever(once=True)
    else:
        start_health_server()
        run_forever()

    
