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
    python jk_bot.py --backtest         -> research: replay the history with the current bot rules and follow every signal to its end
    python jk_bot.py --backtest2        -> research v2: WEEX limit-order fees, filters, 1% risk account simulation
    python jk_bot.py --backtest3        -> research v3: SIGNAL QUALITY (TP1 before SL, reach TP2/TP3, flips, opposite signals)
    python jk_bot.py --get-chat-id      -> print YOUR Telegram chat id (press START on your bot first)
"""
import json
import math
import os
import re
import sys
import threading
import time
from bisect import bisect_right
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
TIMEFRAMES = ["1h", "4h", "1d", "1w"]   # supported: 15m 30m 1h 4h 1d 1w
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
MEXC_BASE = "https://contract.mexc.com"
MEXC_REAL = os.environ.get("MEXC_REAL", "0") == "1"   # 1 = use MEXC realOpen/realHigh/... instead of the normal candle fields
ONCE_WINDOW = int(os.environ.get("ONCE_WINDOW", "1800"))   # --once: only scan candles that closed within this many seconds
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


def simulate(D, tfmin, tf=None, sim_bars=3000):
    """Returns events: (bar_index, engine, runner, 'LONG'/'SHORT', ep, sl, t1, t2, t3, tp_already_hit, still_active, fixed_sl_pct)"""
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
                track(A, False, h[i], l[i])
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
    """MEXC futures public API (limit 20 requests / 2 s -> we stay near 7 / s). Returns the JSON dict or None."""
    for attempt in range(5):
        with _MLOCK:
            wait = _MLAST[0] + 0.14 - time.time()
            if wait > 0:
                time.sleep(wait)
            _MLAST[0] = time.time()
        try:
            r = SESSION.get(MEXC_BASE + path, params=params, timeout=20, headers={"User-Agent": "Mozilla/5.0"})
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
        LAST_ERR[0] = "MEXC HTTP %d on %s: %s" % (r.status_code, path, r.text[:120].replace("\n", " "))
        if r.status_code == 429:
            time.sleep(5 * (attempt + 1))
            continue
        if r.status_code in (403, 451):
            raise RuntimeError("MEXC API blocked from this network/server (HTTP %d)" % r.status_code)
        time.sleep(2)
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


def fetch_klines(sym, interval, limit):
    """-> ascending list of [open_ms, o, h, l, c, volume, quote_volume] (floats) or None"""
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


def load_state():
    """Memory of what was already sent / scanned (so the same signal is never sent twice). Old entries are dropped."""
    try:
        with open(STATE_FILE, "r") as f:
            st = json.load(f)
    except Exception:
        return {}
    cutoff = (time.time() - 10 * 86400) * 1000
    return {k: v for k, v in st.items() if isinstance(v, (int, float)) and v >= cutoff}


def save_state(st):
    try:
        with open(STATE_FILE, "w") as f:
            json.dump(st, f)
    except Exception as ex:
        print("state save error:", ex)


def fmt(x, dec):
    return ("{:,.%df}" % dec).format(x)


def tf_label(tf):
    return tf.upper()


def build_message(name, tf, side, evs, dec, wm, wmap_known, last_close):
    """wm = ((weex_symbol, weex_precision), price_multiplier) or None

    LONG | BTCUSDT.P | 1H
    EN: 45,705.0
    SL: 44,400.4 (2.9%)
    TP1: 47,009.6
    TP2: 48,351.3
    TP3: 49,731.4
    Current Price: 46,683.9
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
    lines = ["%s %s | %s.P | %s%s" % (icon, side, shown, tf_label(tf), tag)]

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
    ev = dedupe_last_bar(ev, last_i)
    if not ev:
        return None
    return sym, D["t"][-1], ev, D["c"][-1]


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
    for sym, bar_t, evs, last_close in found:
        info = syms[sym]
        wm = weex_match(info["base"], wmap) if wmap else None
        for side in ("LONG", "SHORT"):
            se = [e for e in evs if e[3] == side]
            if not se:
                continue
            key = "%s|%s|%s" % (sym, tf, side)
            if not FORCE_RESCAN and state.get(key) == bar_t:
                continue                                   # already sent for this candle
            msgs.append((key, bar_t, build_message(info["name"], tf, side, se, info["dec"], wm, bool(wmap), last_close)))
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
    for key, bar_t, m in send:
        if tg_send(m):
            state[key] = bar_t                             # remember only what was really delivered
        time.sleep(1.1)
    if MAX_SIGNALS > 0 and len(msgs) > MAX_SIGNALS:
        rest = msgs[MAX_SIGNALS:]
        if tg_send("➕ %d more signals (%s):\n%s" % (len(rest), tf_label(tf), "\n".join(m.split("\n")[0] for _, _, m in rest[:60]))):
            for key, bar_t, _ in rest:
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
        if tf not in TF_MIN or (DATA_SOURCE == "mexc" and tf not in MEXC_INT):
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
# STUDY (research only - it does NOT change the live signal logic)
# Re-plays the last N days. At every 5-minute step the PARTIAL candle (what TradingView shows live) is fed into the very
# same engines, and we measure: how long a signal stays alive, whether it is still alive when the candle closes,
# and how far price has already travelled from the entry (EN) at the moment an alert could have been sent.
# ------------------------------------------------------------
STUDY_DAYS = int(os.environ.get("STUDY_DAYS", "14"))
STUDY_COINS = int(os.environ.get("STUDY_COINS", "12"))
STUDY_TFS = [x for x in os.environ.get("STUDY_TFS", "1h,4h").split(",") if x]
STUDY_WINDOW = 420                     # bars fed to the engines at every step
STUDY_SIM = 300                        # bars replayed for the trade state at every step
STUDY_RULES = {"1h": [1, 2, 3, 4, 6], "4h": [1, 3, 6, 12, 24]}   # signal must survive this many consecutive 5-minute scans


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


def fetch_m5(sym, start_s, end_s):
    rows = {}
    a = int(start_s)
    while a < end_s:
        b = int(min(end_s, a + 1900 * 300))
        js = mexc_get("/api/v1/contract/kline/" + sym, {"interval": "Min5", "start": a, "end": b})
        d = js.get("data") if isinstance(js, dict) else None
        if isinstance(d, dict) and d.get("time"):
            try:
                for r in mexc_rows(d):
                    rows[r[0]] = r
            except (ValueError, IndexError, TypeError, KeyError):
                pass
        a = b
    return [rows[k] for k in sorted(rows)]


def _metrics(e, price):
    """moved_R: how far price already is from EN (in R, + = in the signal direction). rr_left: reward/risk to TP3 from price with the same SL."""
    en, sl, tp3 = e[4], e[5], e[8]
    risk = abs(sl - en)
    if e[3] == "LONG":
        moved, rem_risk, rem_reward = price - en, price - sl, tp3 - price
    else:
        moved, rem_risk, rem_reward = en - price, sl - price, price - tp3
    return moved / risk, (rem_reward / rem_risk if rem_risk > 0 else NAN)


def study_compute(args):
    """Heavy part (runs in a worker process). Returns tuples (tf, engine, side, rule, alive_at_close, moved_R, rr_left, minute)."""
    sym, tf, hist, m5, htf_rows, period_start, now_ts = args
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
    out = []
    for k in range(ncand):
        g = groups.get(k)
        if not g or len(g) != nsnap:
            continue                                         # incomplete candle (no trading): skip it
        t_open = (period_start + k * tf_s) * 1000
        o0 = g[0][1]
        hh, ll, vv = -1e300, 1e300, 0.0
        snaps = []
        for j, r in enumerate(g):
            hh, ll, vv = max(hh, r[2]), min(ll, r[3]), vv + r[5]
            D = {key: base[key][-(STUDY_WINDOW - 1):] for key in base}
            D["t"].append(t_open); D["o"].append(o0); D["h"].append(hh); D["l"].append(ll); D["c"].append(r[4]); D["v"].append(vv)
            hE, hV, hA, hB, hBr = align_htf(D["t"], tf_ms, H)
            lE, lV, lA, lB, lBr = align_htf([t_open], (j + 1) * 300000, H)      # HTF as known at THIS moment of the candle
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
        keys = set()
        for sg in snaps:
            keys |= set(sg)
        for key in keys:
            exists = [key in sg for sg in snaps]
            valid = [(key in sg and not sg[key][1]) for sg in snaps]
            alive = exists[-1]
            if valid[-1]:
                e, _, price = snaps[-1][key]
                mr, rr = _metrics(e, price)
                out.append((tf, key[0], key[1], 0, alive, mr, rr, nsnap * 5))
            for m in STUDY_RULES.get(tf, []):
                streak = 0
                for j in range(nsnap):
                    streak = streak + 1 if valid[j] else 0
                    if streak == m:
                        e, _, price = snaps[j][key]
                        mr, rr = _metrics(e, price)
                        out.append((tf, key[0], key[1], m, alive, mr, rr, (j + 1) * 5))
                        break
            if alive:
                out.append((tf, key[0], key[1], -1, True, NAN, NAN, (exists.index(True) + 1) * 5))
        base["t"].append(t_open); base["o"].append(o0); base["h"].append(hh); base["l"].append(ll)
        base["c"].append(g[-1][4]); base["v"].append(vv)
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
        lines.append("📊 STUDY %s | %d coins | %d days | MEXC | scan = every 5 min" % (tf_label(tf), ncoins, STUDY_DAYS))
        tf_min = TF_MIN[tf]
        for e in range(3):
            lines.append("%s" % ENG_NAMES[e])
            tm = [r for r in recs if r[0] == tf and r[1] == e and r[3] == -1]
            if tm:
                lines.append("  signals alive at close: %d | first seen (median) at minute %g of %d" % (len(tm), _med([r[7] for r in tm]), tf_min))
            for rule in [0] + STUDY_RULES.get(tf, []):
                rr_ = [r for r in recs if r[0] == tf and r[1] == e and r[3] == rule]
                if not rr_:
                    continue
                alive = 100.0 * sum(1 for r in rr_ if r[4]) / len(rr_)
                label = "at candle close" if rule == 0 else "after %d scan%s (%dm)" % (rule, "" if rule == 1 else "s", rule * 5)
                lines.append("  %-22s alerts %3d (%.1f/day) | still alive %3.0f%% | price already moved %.2fR | RR left %.2f" % (
                    label, len(rr_), len(rr_) / float(STUDY_DAYS), alive, _med([r[5] for r in rr_]), _med([r[6] for r in rr_])))
        lines.append("")
    lines.append("moved R = distance price had already travelled from EN (1R = SL distance). RR left = reward/risk to TP3 from that price. Script gives 3.0 at EN.")
    return lines


def run_study():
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
    for sym in top:
        htf = [k for k in (fetch_klines(sym, "4h", 1000) or []) if k[0] + 4 * 3600 * 1000 <= now_ms]
        m5 = fetch_m5(sym, m5_from, int(now_ts))
        print("  %s: %d x 5m candles, %d x 4h candles" % (syms[sym]["name"], len(m5), len(htf)))
        if len(m5) < 500 or len(htf) < 40:
            continue
        for tf in STUDY_TFS:
            tf_ms = TF_MIN[tf] * 60000
            hist = [k for k in (fetch_klines(sym, tf, 1000) or []) if k[0] + tf_ms <= now_ms and k[0] < starts[tf] * 1000]
            if len(hist) < 300:
                continue
            tasks.append((sym, tf, hist, m5, htf, starts[tf], now_ts))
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


# ------------------------------------------------------------
# BACKTEST (research only). Replays the history with the LIVE engines and the LIVE alert filters, exactly as the bot works today
# (alert after the candle closes, stale skip, opposite-signal block), and follows every signal to its end.
# Two entry models are reported side by side:
#   ALERT = you enter at the close of the signal candle (what the Telegram message really gives you)
#   EN    = you enter at the script's EN (the previous close = what the TradingView box shows)
# Trade management = the script's own: SL -> entry after TP1, SL -> TP1 after TP2, exit at TP3.
# ------------------------------------------------------------
BT_TFS = [x for x in os.environ.get("BT_TFS", "1h,4h,1d,1w").split(",") if x]
BT_COINS = int(os.environ.get("BT_COINS", "0"))                 # 0 = every liquid crypto coin
BT_FEE_PCT = float(os.environ.get("BT_FEE_PCT", "0.06"))        # per side, % of price (taker)
BT_CAPS = {"15m": 90, "1h": 365, "4h": 1095, "1d": 1500, "1w": 3650}   # max days of history per timeframe
BT_MIN_BARS = 100                                                # same minimum as the live bot
BT_OUT_DIR = os.environ.get("BT_OUT_DIR", ".")


def build_htf_full(klines):
    t = [int(k[0]) for k in klines]
    o = [float(k[1]) for k in klines]
    c = [float(k[4]) for k in klines]
    v = [float(k[5]) for k in klines]
    return {"t": t, "o": o, "c": c, "v": v, "ema": ema(c, 200), "avg": sma(v, VOL_LEN)}


def fetch_hist(sym, tf, days, now_ts):
    tf_s = TF_MIN[tf] * 60
    mi = MEXC_INT[tf]
    end = int(now_ts)
    a = end - int(days * 86400)
    rows = {}
    while a < end:
        b = min(end, a + 1900 * tf_s)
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
    return [rows[k] for k in sorted(rows) if k + tf_s * 1000 <= now_ms]


def simulate_bt(D, tfmin, tf=None):
    """Same trade logic as simulate() (it must give identical events); additionally remembers which trade an opposite signal cancelled."""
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
    """Follow one trade from the bar after the signal.  policy 'strict' = if a bar touches both the stop and a target the stop comes
    first; 'script' = the script's own order (targets first).  Returns (class, stage_reached, exit_bar, R_single, R_thirds).
    class: SL | BE (TP1 then stopped at entry) | TP2s (TP2 then stopped at TP1) | TP3 | FLIP (cancelled by an opposite signal) | OPEN"""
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
    """Heavy part (worker process): returns (trades, counters). One trade tuple per alert signal of every engine."""
    sym, name, tf, rows, htf_rows = args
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
    cnt = {"raw": 0, "stale": 0, "conflict": 0, "sent": 0, "open": 0}
    out = []
    c, t = D["c"], D["t"]
    for i in sorted(by_bar):
        alertable = [e for e in by_bar[i] if ENG_ALERT[e[1]] and not (e[2] == 4 and not ALERT_SLOT_C)]
        if not alertable:
            continue
        cnt["raw"] += len(alertable)
        if BLOCK_OPPOSITE_SAME_TF and len(set(e[3] for e in alertable)) > 1:
            cnt["conflict"] += 1
            continue
        kept, seen = [], set()
        for e in alertable:
            if SKIP_STALE and (e[9] or not e[10]):
                cnt["stale"] += 1
                continue
            key = (e[1], e[3])
            if key in seen:
                continue
            seen.add(key)
            kept.append(e)
        first_of_side = {}
        for e in kept:
            first_of_side.setdefault(e[3], e)
        for e in kept:
            side, ep0, sl0, t1, t2, t3 = e[3], e[4], e[5], e[6], e[7], e[8]
            alert_px = c[i]
            row = [tf, name, e[1], side, t[i], 1 if first_of_side[side] is e else 0, ep0, sl0, t1, t2, t3, alert_px]
            risk0 = abs(ep0 - sl0)
            row.append((alert_px - ep0) / risk0 * (1.0 if side == "LONG" else -1.0))          # moved_R at alert time
            ok = True
            for entry in (alert_px, ep0):                                                       # ALERT model first, then EN model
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


# trade tuple layout: 0 tf,1 coin,2 engine,3 side,4 ts,5 primary,6 EN,7 SL,8 TP1,9 TP2,10 TP3,11 alert_px,12 moved_R,
#   ALERT model: 13 cls,14 stage,15 exit_ts,16 R,17 R_thirds,18 cost,19 R_script   |   EN model: 20..26 (same order)
_BT_OFF = {"ALERT": 13, "EN": 20}


def bt_stats(trs, model):
    o = _BT_OFF[model]
    done = [r for r in trs if r[o] != "OPEN"]
    n = len(done)
    if n == 0:
        return None
    cls = {}
    for r in done:
        cls[r[o]] = cls.get(r[o], 0) + 1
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
    return {
        "n": n, "cls": cls,
        "r1": 100.0 * sum(1 for r in done if r[o + 1] >= 1) / n, "r2": 100.0 * sum(1 for r in done if r[o + 1] >= 2) / n,
        "r3": 100.0 * sum(1 for r in done if r[o + 1] >= 3) / n,
        "win": 100.0 * sum(1 for x in net if x > 0) / n, "avg": sum(net) / n, "avg_t": sum(nett) / n,
        "avg_gross": sum(r[o + 3] for r in done) / n, "avg_script": sum(r[o + 6] - r[o + 5] for r in done) / n,
        "pf": (gp / gl) if gl > 0 else float("inf"), "dd": dd, "streak": best_streak, "total": sum(net),
    }


def _bt_row(label, st):
    if not st:
        return "  %-9s no trades" % label
    pc = lambda k: 100.0 * st["cls"].get(k, 0) / st["n"]
    return ("  %-9s n=%d | SL %.0f%% BE %.0f%% TP2s %.0f%% TP3 %.0f%% FLIP %.0f%% | reached TP1 %.0f%% TP2 %.0f%% TP3 %.0f%% | win %.0f%% | avg %+.2fR "
            "(thirds %+.2fR, script-order %+.2fR) | PF %.2f | maxDD %.1fR | worst losing run %d" % (
                label, st["n"], pc("SL"), pc("BE"), pc("TP2s"), pc("TP3"), pc("FLIP"), st["r1"], st["r2"], st["r3"], st["win"],
                st["avg"], st["avg_t"], st["avg_script"], min(st["pf"], 99.0), st["dd"], st["streak"]))


def bt_report(trades, counters, ncoins):
    lines = ["BACKTEST of the CURRENT bot (alerts at candle close, stale skipped, opposite signals blocked) | MEXC | %d coins | fee %.2f%% per side" % (ncoins, BT_FEE_PCT),
             "R = SL distance. avg/PF/DD are NET of fees. 'thirds' = 1/3 closed at each TP. 'script-order' = a bar touching stop and target counts the target first (optimistic).",
             "SL=stopped before TP1 | BE=TP1 then stopped at entry | TP2s=TP2 then stopped at TP1 | TP3 | FLIP=cancelled by an opposite signal.", ""]
    for tf in BT_TFS:
        trs = [r for r in trades if r[0] == tf]
        cn = counters.get(tf, {})
        span = ""
        if trs:
            span = " | %s to %s" % (datetime.fromtimestamp(min(r[4] for r in trs) / 1000, timezone.utc).strftime("%Y-%m-%d"),
                                    datetime.fromtimestamp(max(r[4] for r in trs) / 1000, timezone.utc).strftime("%Y-%m-%d"))
        lines.append("📈 %s | signals sent %d (engine-level %d) | skipped: stale %d, opposite %d, still open %d%s" % (
            tf_label(tf), sum(1 for r in trs if r[5]), len(trs), cn.get("stale", 0), cn.get("conflict", 0), cn.get("open", 0), span))
        for model, title in (("ALERT", "entry = price at the alert (candle close)"), ("EN", "entry = script EN (TradingView box)")):
            lines.append(" %s: %s" % (model, title))
            for e in range(3):
                lines.append(_bt_row(ENG_NAMES[e], bt_stats([r for r in trs if r[2] == e], model)))
            lines.append(_bt_row("ALL msgs", bt_stats([r for r in trs if r[5]], model)))
        lines.append(" Chase buckets (ALL msgs, ALERT entry): price already moved from EN when the alert was sent")
        prim = [r for r in trs if r[5]]
        for lo, hi, lab in ((-9e9, 0.0, "behind EN (<0R)"), (0.0, 0.25, "0 - 0.25R"), (0.25, 0.5, "0.25 - 0.5R"), (0.5, 1.0, "0.5 - 1R"), (1.0, 9e9, "above 1R")):
            st = bt_stats([r for r in prim if lo <= r[12] < hi], "ALERT")
            lines.append("   %-16s %s" % (lab, ("n=%d | win %.0f%% | avg %+.2fR | PF %.2f" % (st["n"], st["win"], st["avg"], min(st["pf"], 99.0))) if st else "-"))
        lines.append("")
    return lines


def bt_write_csv(trades, path):
    import csv
    head = ["tf", "coin", "engine", "side", "candle_open_utc", "is_message", "EN", "SL", "TP1", "TP2", "TP3", "alert_price", "moved_R"]
    for m in ("ALERT", "EN"):
        head += ["%s_class" % m, "%s_stage" % m, "%s_exit_utc" % m, "%s_R" % m, "%s_R_thirds" % m, "%s_fee_R" % m, "%s_R_script_order" % m]
    with open(path, "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(head)
        for r in trades:
            row = list(r)
            row[2] = ENG_NAMES[r[2]]
            for k in (4, 15, 22):
                row[k] = datetime.fromtimestamp(r[k] / 1000, timezone.utc).strftime("%Y-%m-%d %H:%M")
            w.writerow(row)


def run_backtest():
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
    print("backtest: %d coins, timeframes %s, fee %.2f%%/side" % (len(coins), ",".join(BT_TFS), BT_FEE_PCT))
    htf_days = min(1700, max(BT_CAPS[tf] for tf in BT_TFS) + 60)
    from concurrent.futures import ProcessPoolExecutor
    trades, counters = [], {}
    pending = []
    t0 = time.time()

    def harvest(block):
        for fu in list(pending):
            if block or fu.done():
                pending.remove(fu)
                try:
                    tr, cn = fu.result()
                except Exception as err:
                    print("worker error:", err)
                    continue
                trades.extend(tr)
                tfk = tr[0][0] if tr else None
                return_counts.append((fu_tf[fu], cn))

    return_counts = []
    fu_tf = {}
    with ProcessPoolExecutor(max_workers=max(1, min(4, os.cpu_count() or 1))) as ex:
        for idx, sym in enumerate(coins):
            htf = fetch_hist(sym, "4h", htf_days, now_ts)
            if len(htf) < 100:
                continue
            for tf in BT_TFS:
                rows = fetch_hist(sym, tf, BT_CAPS[tf], now_ts)
                if len(rows) < BT_MIN_BARS:
                    continue
                fu = ex.submit(bt_compute, (sym, syms[sym]["name"], tf, rows, htf))
                fu_tf[fu] = tf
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
    lines = bt_report(trades, counters, len(coins))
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
    for ln in lines:
        if len(chunk) + len(ln) > 3500:
            tg_send(chunk)
            chunk = ""
        chunk += ln + "\n"
    if chunk.strip():
        tg_send(chunk)


# ------------------------------------------------------------
# BACKTEST v2 (research only). Same signals as v1 (the current bot rules), but:
#  - fees of a LIMIT-order trader on WEEX (VIP 0 futures: maker 0.02%, taker 0.08%): entry and TP exits are limit (maker),
#    stop-loss / break-even stop / opposite-signal exits are market (taker)
#  - filter tables (side, SL size, BTC trend, coin liquidity, chase) with a "first 2/3 vs last 1/3 of the time" check
#  - ACCOUNT simulation: risk 1% of the account per trade, max 5 open trades when the market is good, otherwise 1
# ------------------------------------------------------------
BT_MAKER_PCT = float(os.environ.get("BT_MAKER_PCT", "0.02"))
BT_TAKER_PCT = float(os.environ.get("BT_TAKER_PCT", "0.08"))
BT_RISK_PCT = float(os.environ.get("BT_RISK_PCT", "1.0"))
BT_MAX_OPEN = int(os.environ.get("BT_MAX_OPEN", "5"))
# trade tuple: 0 tf,1 coin,2 engine,3 side,4 signal candle open ts,5 is_message,6 EN,7 SL,8 TP1,9 TP2,10 TP3,11 alert price,12 moved_R,
#   13 SL %,14 coin liquidity rank,15 BTC 4H trend (+1 above EMA200 / -1 below),16 BTC 1D trend (EMA50)
#   ALERT block 17..25, EN block 26..34: cls, stage, entry_ts, exit_ts, R, R_thirds, cost_single_R, cost_thirds_R, R_script_order
_B2 = {"ALERT": 17, "EN": 26}


def _fee_costs(cls, stage, entry, risk):
    mk, tk = BT_MAKER_PCT / 100.0, BT_TAKER_PCT / 100.0
    k = entry / risk
    cost_single = (mk + (mk if cls == "TP3" else tk)) * k
    taker_part = 0.0 if cls == "TP3" else (3 - min(stage, 2)) / 3.0
    cost_thirds = (mk + mk * (1.0 - taker_part) + tk * taker_part) * k
    return cost_single, cost_thirds


def _trend_state(closes, states, ts):
    i = bisect_right(closes, ts) - 1
    return states[i] if i >= 0 else 0


def bt2_compute(args):
    sym, name, tf, rows, htf_rows, rank, reg = args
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
    cnt = {"raw": 0, "stale": 0, "conflict": 0, "sent": 0, "open": 0}
    out = []
    c, t = D["c"], D["t"]
    for i in sorted(by_bar):
        alertable = [e for e in by_bar[i] if ENG_ALERT[e[1]] and not (e[2] == 4 and not ALERT_SLOT_C)]
        if not alertable:
            continue
        cnt["raw"] += len(alertable)
        if BLOCK_OPPOSITE_SAME_TF and len(set(e[3] for e in alertable)) > 1:
            cnt["conflict"] += 1
            continue
        kept, seen = [], set()
        for e in alertable:
            if SKIP_STALE and (e[9] or not e[10]):
                cnt["stale"] += 1
                continue
            key = (e[1], e[3])
            if key in seen:
                continue
            seen.add(key)
            kept.append(e)
        first_of_side = {}
        for e in kept:
            first_of_side.setdefault(e[3], e)
        alert_ts = t[i] + tf_ms
        b4 = _trend_state(reg[0], reg[1], alert_ts)
        b1 = _trend_state(reg[2], reg[3], alert_ts)
        for e in kept:
            side, ep0, sl0, t1, t2, t3 = e[3], e[4], e[5], e[6], e[7], e[8]
            alert_px = c[i]
            risk0 = abs(ep0 - sl0)
            row = [tf, name, e[1], side, t[i], 1 if first_of_side[side] is e else 0, ep0, sl0, t1, t2, t3, alert_px,
                   (alert_px - ep0) / risk0 * (1.0 if side == "LONG" else -1.0), risk0 / ep0 * 100.0, rank, b4, b1]
            ok = True
            for entry, entry_ts in ((alert_px, alert_ts), (ep0, t[i])):
                st = trade_outcome(D, i, side, ep0, sl0, t1, t2, t3, entry, e[12], "strict")
                sc = trade_outcome(D, i, side, ep0, sl0, t1, t2, t3, entry, e[12], "script")
                if st is None or sc is None:
                    ok = False
                    break
                risk = abs(entry - sl0)
                cs, ct = _fee_costs(st[0], st[1], entry, risk)
                row += [st[0], st[1], entry_ts, t[st[2]] + tf_ms, st[3], st[4], cs, ct, sc[3]]
            if not ok:
                continue
            if row[17] == "OPEN":
                cnt["open"] += 1
            cnt["sent"] += 1
            out.append(tuple(row))
    return out, cnt


def r_stats(trs, model):
    o = _B2[model]
    done = [r for r in trs if r[o] != "OPEN"]
    n = len(done)
    if n == 0:
        return None
    cls = {}
    for r in done:
        cls[r[o]] = cls.get(r[o], 0) + 1
    net = [r[o + 4] - r[o + 6] for r in done]
    nett = [r[o + 5] - r[o + 7] for r in done]
    gp = sum(x for x in net if x > 0)
    gl = -sum(x for x in net if x < 0)
    return {"n": n, "cls": cls, "win": 100.0 * sum(1 for x in net if x > 0) / n, "avg": sum(net) / n, "avg_t": sum(nett) / n,
            "pf": (gp / gl) if gl > 0 else float("inf"),
            "r1": 100.0 * sum(1 for r in done if r[o + 1] >= 1) / n, "r2": 100.0 * sum(1 for r in done if r[o + 1] >= 2) / n,
            "r3": 100.0 * sum(1 for r in done if r[o + 1] >= 3) / n}


def acct_sim(trs, mode, model="ALERT"):
    """Account with risk BT_RISK_PCT per trade. mode: single | max | reg4 | reg1d.
    reg4 / reg1d = up to BT_MAX_OPEN trades while the market is 'good' (BTC trend agrees with the trade direction), else only 1."""
    import heapq
    o = _B2[model]
    items = sorted([r for r in trs if r[o] != "OPEN"], key=lambda r: (r[o + 2], r[14]))
    if not items:
        return None
    equity, peak, maxdd = 100.0, 100.0, 0.0
    heap, seq = [], 0
    taken = skipped = wins = 0
    sumr = gp = gl = 0.0
    streak = best = 0

    def realize(upto):
        nonlocal equity, peak, maxdd, wins, sumr, gp, gl, streak, best
        while heap and heap[0][0] <= upto:
            _, _, r_net, risk_amt = heapq.heappop(heap)
            equity += r_net * risk_amt
            peak = max(peak, equity)
            maxdd = max(maxdd, (peak - equity) / peak * 100.0)
            sumr += r_net
            if r_net > 0:
                wins += 1
                gp += r_net
                streak = 0
            else:
                gl += -r_net
                streak += 1
                best = max(best, streak)

    for r in items:
        realize(r[o + 2])
        if mode == "single":
            cap = 1
        elif mode == "max":
            cap = BT_MAX_OPEN
        else:
            st = r[15] if mode == "reg4" else r[16]
            good = (r[3] == "LONG" and st > 0) or (r[3] == "SHORT" and st < 0)
            cap = BT_MAX_OPEN if good else 1
        if len(heap) < cap:
            seq += 1
            heapq.heappush(heap, (r[o + 3], seq, r[o + 4] - r[o + 6], equity * BT_RISK_PCT / 100.0))
            taken += 1
        else:
            skipped += 1
    realize(1e30)
    years = max(1e-9, (max(r[o + 3] for r in items) - min(r[o + 2] for r in items)) / (365.25 * 86400000.0))
    ret = equity / 100.0 - 1.0
    if years < 0.25:
        cagr = NAN                                   # too short a period to quote a yearly figure
    elif equity > 0:
        try:
            cagr = ((equity / 100.0) ** (1.0 / years) - 1.0)
        except OverflowError:
            cagr = float("inf")
    else:
        cagr = -1.0
    return {"taken": taken, "skipped": skipped, "win": 100.0 * wins / max(1, taken), "avg": sumr / max(1, taken),
            "ret": ret * 100.0, "cagr": cagr * 100.0, "dd": maxdd, "streak": best, "pf": (gp / gl) if gl > 0 else float("inf"), "years": years}


def _row2(label, st, extra=""):
    if not st:
        return "  %-10s no trades" % label
    pc = lambda k: 100.0 * st["cls"].get(k, 0) / st["n"]
    return "  %-10s n=%d | SL %.0f%% BE %.0f%% TP2s %.0f%% TP3 %.0f%% FLIP %.0f%% | reached TP1 %.0f%% TP2 %.0f%% TP3 %.0f%% | win %.0f%% | avg %+.2fR (thirds %+.2fR) | PF %.2f%s" % (
        label, st["n"], pc("SL"), pc("BE"), pc("TP2s"), pc("TP3"), pc("FLIP"), st["r1"], st["r2"], st["r3"], st["win"], st["avg"], st["avg_t"], min(st["pf"], 99.0), extra)


def _flt(label, trs, cut):
    st = r_stats(trs, "ALERT")
    if not st or st["n"] < 30:
        return "   %-18s n=%d (too few)" % (label, len(trs))
    a = r_stats([r for r in trs if r[4] <= cut], "ALERT")
    b = r_stats([r for r in trs if r[4] > cut], "ALERT")
    return "   %-18s n=%d | win %.0f%% | avg %+.2fR | PF %.2f | first 2/3: %s | last 1/3: %s" % (
        label, st["n"], st["win"], st["avg"], min(st["pf"], 99.0),
        ("%+.2fR" % a["avg"]) if a else "-", ("%+.2fR" % b["avg"]) if b else "-")


def bt2_report(trades, counters, ncoins):
    lines = ["BACKTEST v2 of the CURRENT bot (alert at candle close, stale skipped, opposite signals blocked) | MEXC | %d coins" % ncoins,
             "Fees = WEEX VIP0 futures, limit-order trader: maker %.3f%%, taker %.3f%%. Entry + TP exits = maker, stop / break-even stop / flip = taker. Funding not included." % (BT_MAKER_PCT, BT_TAKER_PCT),
             "Entry = the price at the ALERT (candle close), levels = the message levels. avg/PF are NET of fees. R = SL distance.",
             "SL=stopped before TP1 | BE=TP1 then stopped at entry | TP2s=TP2 then stopped at TP1 | TP3 | FLIP=cancelled by an opposite signal.",
             "Account: risk %.1f%% of the account per trade, compounding; 'good market' = BTC trend agrees with the trade direction." % BT_RISK_PCT, ""]
    for tf in BT_TFS:
        trs = [r for r in trades if r[0] == tf]
        cn = counters.get(tf, {})
        prim = [r for r in trs if r[5]]
        if not trs:
            lines += ["📈 %s | no data" % tf_label(tf), ""]
            continue
        ts_sorted = sorted(r[4] for r in trs)
        cut = ts_sorted[int(len(ts_sorted) * 2 / 3)]
        span = "%s to %s" % (datetime.fromtimestamp(ts_sorted[0] / 1000, timezone.utc).strftime("%Y-%m-%d"),
                             datetime.fromtimestamp(ts_sorted[-1] / 1000, timezone.utc).strftime("%Y-%m-%d"))
        lines.append("📈 %s | messages %d | skipped: stale %d, opposite %d | %s" % (tf_label(tf), len(prim), cn.get("stale", 0), cn.get("conflict", 0), span))
        lines.append(" ENGINES (entry at alert price)")
        for e in range(3):
            lines.append(_row2(ENG_NAMES[e], r_stats([r for r in trs if r[2] == e], "ALERT")))
        lines.append(_row2("ALL msgs", r_stats(prim, "ALERT")))
        mo = [r for r in trs if r[2] == 2]
        sa, se = r_stats(mo, "ALERT"), r_stats(mo, "EN")
        if sa and se:
            lines.append("  Momentum: alert at candle CLOSE avg %+.2fR PF %.2f | if alerted at candle OPEN (entry = EN) avg %+.2fR PF %.2f" % (
                sa["avg"], min(sa["pf"], 99.0), se["avg"], min(se["pf"], 99.0)))
        lines.append(" FILTERS on ALL msgs (n, win, avg R, PF | avg R in the first 2/3 of the period vs the last 1/3 - a real filter must work in both)")
        lines.append(_flt("LONG", [r for r in prim if r[3] == "LONG"], cut))
        lines.append(_flt("SHORT", [r for r in prim if r[3] == "SHORT"], cut))
        if tf in ("15m", "1h"):
            for lo, hi, lab in ((0, 1.5, "SL < 1.5%"), (1.5, 2.5, "SL 1.5-2.5%"), (2.5, 3.5, "SL 2.5-3.5%"), (3.5, 5, "SL 3.5-5%"), (5, 99, "SL > 5%")):
                lines.append(_flt(lab, [r for r in prim if lo <= r[13] < hi], cut))
        lines.append(_flt("BTC 4H agrees", [r for r in prim if (r[3] == "LONG" and r[15] > 0) or (r[3] == "SHORT" and r[15] < 0)], cut))
        lines.append(_flt("BTC 4H against", [r for r in prim if (r[3] == "LONG" and r[15] < 0) or (r[3] == "SHORT" and r[15] > 0)], cut))
        lines.append(_flt("BTC 1D agrees", [r for r in prim if (r[3] == "LONG" and r[16] > 0) or (r[3] == "SHORT" and r[16] < 0)], cut))
        lines.append(_flt("BTC 1D against", [r for r in prim if (r[3] == "LONG" and r[16] < 0) or (r[3] == "SHORT" and r[16] > 0)], cut))
        for lo, hi, lab in ((0, 10, "top 10 by volume"), (10, 30, "volume rank 11-30"), (30, 9999, "volume rank 31+")):
            lines.append(_flt(lab, [r for r in prim if lo <= r[14] < hi], cut))
        for lo, hi, lab in ((-9e9, 0.0, "moved <0R at alert"), (0.0, 0.25, "moved 0-0.25R"), (0.25, 0.5, "moved 0.25-0.5R"), (0.5, 9e9, "moved >0.5R")):
            lines.append(_flt(lab, [r for r in prim if lo <= r[12] < hi], cut))
        lines.append(" ACCOUNT (ALL msgs, risk %.1f%% per trade, start 100)" % BT_RISK_PCT)
        for mode, lab in (("single", "1 trade at a time"), ("max", "max %d open always" % BT_MAX_OPEN),
                          ("reg4", "%d if BTC 4H agrees else 1" % BT_MAX_OPEN), ("reg1d", "%d if BTC 1D agrees else 1" % BT_MAX_OPEN)):
            a = acct_sim(prim, mode)
            if not a:
                continue
            yr = ("%+.0f%%/yr" % a["cagr"]) if a["cagr"] == a["cagr"] and abs(a["cagr"]) != float("inf") else "n/a"
            lines.append("   %-24s taken %d skipped %d | win %.0f%% | avg %+.2fR | account %+.0f%% (%s) | maxDD -%.0f%% | worst losing run %d" % (
                lab, a["taken"], a["skipped"], a["win"], a["avg"], a["ret"], yr, a["dd"], a["streak"]))
        lines.append("")
    return lines


def bt2_write_csv(trades, path):
    import csv
    head = ["tf", "coin", "engine", "side", "candle_open_utc", "is_message", "EN", "SL", "TP1", "TP2", "TP3", "alert_price", "moved_R",
            "SL_pct", "volume_rank", "btc4h_trend", "btc1d_trend"]
    for m in ("ALERT", "EN"):
        head += ["%s_class" % m, "%s_stage" % m, "%s_entry_utc" % m, "%s_exit_utc" % m, "%s_R" % m, "%s_R_thirds" % m,
                 "%s_fee_R" % m, "%s_fee_R_thirds" % m, "%s_R_script_order" % m]
    with open(path, "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(head)
        for r in trades:
            row = list(r)
            row[2] = ENG_NAMES[r[2]]
            for k in (4, 19, 20, 28, 29):
                row[k] = datetime.fromtimestamp(r[k] / 1000, timezone.utc).strftime("%Y-%m-%d %H:%M")
            w.writerow(row)


def run_backtest2():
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
    htf_days = min(1700, max(BT_CAPS[tf] for tf in BT_TFS) + 60)
    print("backtest v2: %d coins, timeframes %s | fees maker %.3f%% taker %.3f%%" % (len(coins), ",".join(BT_TFS), BT_MAKER_PCT, BT_TAKER_PCT))
    # BTC market trend (4H close vs EMA200, 1D close vs EMA50)
    def trend(rows, tf_ms, n):
        cl = [r[4] for r in rows]
        em = ema(cl, n)
        return [r[0] + tf_ms for r in rows], [0 if em[i] != em[i] else (1 if cl[i] > em[i] else -1) for i in range(len(cl))]
    b4 = fetch_hist("BTC_USDT", "4h", htf_days, now_ts)
    b1 = fetch_hist("BTC_USDT", "1d", min(1700, htf_days), now_ts)
    reg = trend(b4, 4 * 3600000, 200) + trend(b1, 86400000, 50)
    print("BTC trend data: %d x 4h, %d x 1d" % (len(b4), len(b1)))
    from concurrent.futures import ProcessPoolExecutor
    trades, return_counts, fu_tf, pending = [], [], {}, []
    t0 = time.time()

    def harvest(block):
        for fu in list(pending):
            if block or fu.done():
                pending.remove(fu)
                try:
                    tr, cn = fu.result()
                except Exception as err:
                    print("worker error:", err)
                    continue
                trades.extend(tr)
                return_counts.append((fu_tf[fu], cn))

    with ProcessPoolExecutor(max_workers=max(1, min(4, os.cpu_count() or 1))) as ex:
        for idx, sym in enumerate(coins):
            htf = fetch_hist(sym, "4h", htf_days, now_ts)
            if len(htf) < 100:
                continue
            for tf in BT_TFS:
                rows = fetch_hist(sym, tf, BT_CAPS[tf], now_ts)
                if len(rows) < BT_MIN_BARS:
                    continue
                fu = ex.submit(bt2_compute, (sym, syms[sym]["name"], tf, rows, htf, idx, reg))
                fu_tf[fu] = tf
                pending.append(fu)
            if idx % 10 == 9:
                print("  fetched %d/%d coins (%d s)" % (idx + 1, len(coins), time.time() - t0))
            harvest(False)
        harvest(True)
    counters = {}
    for tf, cn in return_counts:
        agg = counters.setdefault(tf, {})
        for k, v in cn.items():
            agg[k] = agg.get(k, 0) + v
    print("backtest v2 finished in %d s | %d signals" % (time.time() - t0, len(trades)))
    lines = bt2_report(trades, counters, len(coins))
    text = "\n".join(lines)
    print("\n" + text)
    try:
        with open(os.path.join(BT_OUT_DIR, "bt2_report.txt"), "w") as f:
            f.write(text)
        bt2_write_csv(trades, os.path.join(BT_OUT_DIR, "bt2_trades.csv"))
        print("saved bt2_report.txt and bt2_trades.csv")
    except Exception as err:
        print("could not save files:", err)
    chunk = ""
    for ln in lines:
        if len(chunk) + len(ln) > 3500:
            tg_send(chunk)
            chunk = ""
        chunk += ln + "\n"
    if chunk.strip():
        tg_send(chunk)


# ------------------------------------------------------------
# BACKTEST v3 = SIGNAL QUALITY (research only). No account, no trade cap, no flips as exits.
# Every FRESH signal of the bot (stale ones already removed) is followed from the next candle with its ORIGINAL stop-loss (never moved):
#   TP1 before SL  = the 1:1 win     |  SL before TP1 = the 1:1 loss
#   reach TP2 / TP3 = price touched that level before the stop-loss (stop never moved)
# If one candle touches both the stop and a target, the stop counts first (conservative).
# Every signal is tagged so the opposite-signal rule can be judged with data:
#   clean | conflict (fresh LONG and fresh SHORT on the same bar, split into "flip signal" or not) | opposite signal was stale
# A "flip signal" = a new signal that cancels (Slot D) an older opposite trade of the same engine.
# ------------------------------------------------------------
# signal tuple: 0 tf,1 coin,2 engine,3 runner(0 main / 4 fast),4 side,5 ts,6 EN,7 SL,8 TP1,9 TP2,10 TP3,11 alert price,12 moved_R,13 SL %,
#               14 is_flip,15 group(0 clean,1 conflict-not-flip,2 conflict-flip,3 opposite-stale),16 is_message,
#               17 stage(-1 open,0 SL,1 TP1,2 TP2,3 TP3),18 R to TP1 from ALERT price,19 edge ALERT (net R of a TP1-or-SL trade),20 R to TP1 from EN,21 edge EN


def race_stage(D, i, side, sl0, t1, t2, t3):
    h, l = D["h"], D["l"]
    long_ = side == "LONG"
    stage = 0
    for j in range(i + 1, len(h)):
        hi, lo = h[j], l[j]
        if (lo <= sl0) if long_ else (hi >= sl0):
            return stage
        if long_:
            if hi >= t3:
                return 3
            if hi >= t2:
                stage = max(stage, 2)
            elif hi >= t1:
                stage = max(stage, 1)
        else:
            if lo <= t3:
                return 3
            if lo <= t2:
                stage = max(stage, 2)
            elif lo <= t1:
                stage = max(stage, 1)
    return -1


def tp1_edge(entry, sl0, t1, side, stage):
    """net R of a trade that is closed at TP1 or at the stop (RR 1:1 style), fees of a limit-order trader."""
    risk = abs(entry - sl0)
    sgn = 1.0 if side == "LONG" else -1.0
    r1 = sgn * (t1 - entry) / risk
    mk, tk = BT_MAKER_PCT / 100.0, BT_TAKER_PCT / 100.0
    k = entry / risk
    if stage >= 1:
        return r1, r1 - (mk + mk) * k
    return r1, -1.0 - (mk + tk) * k


def bt3_compute(args):
    sym, name, tf, rows, htf_rows = args
    tfmin = TF_MIN[tf]
    tf_ms = tfmin * 60000
    D = {"t": [int(r[0]) for r in rows], "o": [r[1] for r in rows], "h": [r[2] for r in rows],
         "l": [r[3] for r in rows], "c": [r[4] for r in rows], "v": [r[5] for r in rows]}
    H = build_htf_full(htf_rows)
    D["hEma"], D["hVol"], D["hAvg"], D["hBull"], D["hBear"] = align_htf(D["t"], tf_ms, H)
    events = simulate_bt(D, tfmin, tf)
    flip_set = set()
    for ev in events:
        if ev[12] is not None:                       # this trade was cancelled by an opposite signal of the same engine and slot
            flip_set.add((ev[1], ev[2], ev[12], "SHORT" if ev[3] == "LONG" else "LONG"))
    by_bar = {}
    for ev in events:
        by_bar.setdefault(ev[0], []).append(ev)
    cnt = {"stale": 0, "open": 0, "signals": 0}
    out = []
    c, t = D["c"], D["t"]
    for i in sorted(by_bar):
        alertable = [e for e in by_bar[i] if ENG_ALERT[e[1]] and not (e[2] == 4 and not ALERT_SLOT_C)]
        kept, seen, stale_sides = [], set(), set()
        for e in alertable:
            if SKIP_STALE and (e[9] or not e[10]):
                cnt["stale"] += 1
                stale_sides.add(e[3])
                continue
            key = (e[1], e[3])
            if key in seen:
                continue
            seen.add(key)
            kept.append(e)
        if not kept:
            continue
        fresh_sides = set(e[3] for e in kept)
        first_of_side = {}
        for e in kept:
            first_of_side.setdefault(e[3], e)
        for e in kept:
            side, ep0, sl0, t1, t2, t3 = e[3], e[4], e[5], e[6], e[7], e[8]
            opp = "SHORT" if side == "LONG" else "LONG"
            flip = (e[1], e[2], i, side) in flip_set
            if opp in fresh_sides:
                grp = 2 if flip else 1
            elif opp in stale_sides:
                grp = 3
            else:
                grp = 0
            stage = race_stage(D, i, side, sl0, t1, t2, t3)
            alert_px = c[i]
            risk0 = abs(ep0 - sl0)
            if stage < 0:
                cnt["open"] += 1
                continue
            r1a, ea = tp1_edge(alert_px, sl0, t1, side, stage)
            r1e, ee = tp1_edge(ep0, sl0, t1, side, stage)
            cnt["signals"] += 1
            out.append((tf, name, e[1], e[2], side, t[i], ep0, sl0, t1, t2, t3, alert_px,
                        (alert_px - ep0) / risk0 * (1.0 if side == "LONG" else -1.0), risk0 / ep0 * 100.0,
                        1 if flip else 0, grp, 1 if first_of_side[side] is e else 0, stage, r1a, ea, r1e, ee))
    return out, cnt


def q_stats(rows):
    n = len(rows)
    if n == 0:
        return None
    return {"n": n, "p1": 100.0 * sum(1 for r in rows if r[17] >= 1) / n, "sl": 100.0 * sum(1 for r in rows if r[17] == 0) / n,
            "p2": 100.0 * sum(1 for r in rows if r[17] >= 2) / n, "p3": 100.0 * sum(1 for r in rows if r[17] == 3) / n,
            "r1a": sum(r[18] for r in rows) / n, "ea": sum(r[19] for r in rows) / n, "ee": sum(r[21] for r in rows) / n}


def _q(label, rows, cut=None, entry_en=True):
    st = q_stats(rows)
    if not st:
        return "  %-26s no signals" % label
    txt = "  %-26s n=%d | TP1 before SL %.0f%% (SL first %.0f%%) | reached TP2 %.0f%% TP3 %.0f%% | TP1 is %.2fR away at alert | edge %+.2fR" % (
        label, st["n"], st["p1"], st["sl"], st["p2"], st["p3"], st["r1a"], st["ea"])
    if entry_en:
        txt += " (if entry = EN: %+.2fR)" % st["ee"]
    if cut is not None:
        a = q_stats([r for r in rows if r[5] <= cut])
        b = q_stats([r for r in rows if r[5] > cut])
        txt += " | first 2/3 %s, last 1/3 %s" % (("%+.2fR" % a["ea"]) if a else "-", ("%+.2fR" % b["ea"]) if b else "-")
    return txt


def bt3_report(sigs, counters, ncoins):
    lines = ["SIGNAL QUALITY of the CURRENT bot | MEXC | %d coins | 1:1 style: every fresh signal is followed with its ORIGINAL stop-loss (never moved)" % ncoins,
             "TP1 before SL = win of a 1:1 trade. 'reached TP2/TP3' = price touched that level before the stop-loss. Same candle touching stop and target = stop first.",
             "edge = average NET result in R of a trade closed at TP1 or at the stop (fees: limit entry and TP maker %.3f%%, stop taker %.3f%%); at 1%% risk +0.05R = +0.05%% of the account per trade." % (BT_MAKER_PCT, BT_TAKER_PCT),
             "'TP1 is xR away at alert' = reward/risk left when the message arrives (1.00 would be a perfect 1:1).", ""]
    names = ("Sniper", "Elite", "Momentum")
    for tf in BT_TFS:
        rows = [r for r in sigs if r[0] == tf]
        cn = counters.get(tf, {})
        if not rows:
            lines += ["📈 %s no data" % tf_label(tf), ""]
            continue
        tss = sorted(r[5] for r in rows)
        cut = tss[int(len(tss) * 2 / 3)]
        span = "%s to %s" % (datetime.fromtimestamp(tss[0] / 1000, timezone.utc).strftime("%Y-%m-%d"), datetime.fromtimestamp(tss[-1] / 1000, timezone.utc).strftime("%Y-%m-%d"))
        lines.append("📈 %s | fresh signals %d (stale skipped %d, not finished yet %d) | %s" % (tf_label(tf), len(rows), cn.get("stale", 0), cn.get("open", 0), span))
        lines.append(" A) BY ENGINE")
        for e in range(3):
            lines.append(_q(names[e], [r for r in rows if r[2] == e]))
        lines.append(_q("ALL messages", [r for r in rows if r[16]], cut))
        lines.append(" B) BY SLOT (Main = ATR slot, Fast = Slot C 'catch every signal')")
        for e in range(3):
            for rn, lab in ((0, "Main"), (4, "Fast")):
                lines.append(_q("%s %s" % (names[e], lab), [r for r in rows if r[2] == e and r[3] == rn], entry_en=False))
        lines.append(" C) FLIP signals (a new signal that cancelled an older opposite trade of the same engine) vs normal new signals")
        for e in range(3):
            lines.append(_q("%s normal" % names[e], [r for r in rows if r[2] == e and not r[14]], entry_en=False))
            lines.append(_q("%s flip" % names[e], [r for r in rows if r[2] == e and r[14]], entry_en=False))
        lines.append(" D) OPPOSITE-SIGNAL cases (same coin, same bar)")
        lines.append(_q("clean (no opposite)", [r for r in rows if r[15] == 0], entry_en=False))
        lines.append(_q("fresh LONG vs fresh SHORT", [r for r in rows if r[15] == 1], entry_en=False))
        lines.append(_q("same, but this is a flip", [r for r in rows if r[15] == 2], entry_en=False))
        lines.append(_q("opposite one was stale", [r for r in rows if r[15] == 3], entry_en=False))
        lines.append(" E) BY SIDE")
        lines.append(_q("LONG", [r for r in rows if r[4] == "LONG"], cut, False))
        lines.append(_q("SHORT", [r for r in rows if r[4] == "SHORT"], cut, False))
        lines.append("")
    return lines


def bt3_write_csv(sigs, path):
    import csv
    head = ["tf", "coin", "engine", "slot", "side", "candle_open_utc", "EN", "SL", "TP1", "TP2", "TP3", "alert_price", "moved_R", "SL_pct",
            "is_flip", "group", "is_message", "stage(0=SL,1=TP1,2=TP2,3=TP3)", "R_to_TP1_from_alert", "edge_alert_R", "R_to_TP1_from_EN", "edge_EN_R"]
    with open(path, "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(head)
        for r in sigs:
            row = list(r)
            row[2] = ENG_NAMES[r[2]]
            row[3] = "Fast" if r[3] == 4 else "Main"
            row[5] = datetime.fromtimestamp(r[5] / 1000, timezone.utc).strftime("%Y-%m-%d %H:%M")
            w.writerow(row)


def run_backtest3():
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
    htf_days = min(1700, max(BT_CAPS[tf] for tf in BT_TFS) + 60)
    print("signal-quality backtest: %d coins, timeframes %s" % (len(coins), ",".join(BT_TFS)))
    from concurrent.futures import ProcessPoolExecutor
    sigs, return_counts, fu_tf, pending = [], [], {}, []
    t0 = time.time()

    def harvest(block):
        for fu in list(pending):
            if block or fu.done():
                pending.remove(fu)
                try:
                    tr, cn = fu.result()
                except Exception as err:
                    print("worker error:", err)
                    continue
                sigs.extend(tr)
                return_counts.append((fu_tf[fu], cn))

    with ProcessPoolExecutor(max_workers=max(1, min(4, os.cpu_count() or 1))) as ex:
        for idx, sym in enumerate(coins):
            htf = fetch_hist(sym, "4h", htf_days, now_ts)
            if len(htf) < 100:
                continue
            for tf in BT_TFS:
                rows = fetch_hist(sym, tf, BT_CAPS[tf], now_ts)
                if len(rows) < BT_MIN_BARS:
                    continue
                fu = ex.submit(bt3_compute, (sym, syms[sym]["name"], tf, rows, htf))
                fu_tf[fu] = tf
                pending.append(fu)
            if idx % 10 == 9:
                print("  fetched %d/%d coins (%d s)" % (idx + 1, len(coins), time.time() - t0))
            harvest(False)
        harvest(True)
    counters = {}
    for tf, cn in return_counts:
        agg = counters.setdefault(tf, {})
        for k, v in cn.items():
            agg[k] = agg.get(k, 0) + v
    print("finished in %d s | %d signals" % (time.time() - t0, len(sigs)))
    lines = bt3_report(sigs, counters, len(coins))
    text = "\n".join(lines)
    print("\n" + text)
    try:
        with open(os.path.join(BT_OUT_DIR, "bt3_report.txt"), "w") as f:
            f.write(text)
        bt3_write_csv(sigs, os.path.join(BT_OUT_DIR, "bt3_signals.csv"))
        print("saved bt3_report.txt and bt3_signals.csv")
    except Exception as err:
        print("could not save files:", err)
    chunk = ""
    for ln in lines:
        if len(chunk) + len(ln) > 3500:
            tg_send(chunk)
            chunk = ""
        chunk += ln + "\n"
    if chunk.strip():
        tg_send(chunk)


if __name__ == "__main__":
    try:
        sys.stdout.reconfigure(line_buffering=True)
    except Exception:
        pass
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
    elif a and a[0] == "--backtest2":
        run_backtest2()
    elif a and a[0] == "--backtest3":
        run_backtest3()
    elif a and a[0] == "--check" and len(a) >= 3:
        check(a[1].upper(), a[2].lower())
    elif a and a[0] == "--once":
        run_forever(once=True)
    else:
        start_health_server()
        run_forever()

       
