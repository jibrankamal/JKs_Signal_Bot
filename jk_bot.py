#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
JK's Signal Engine - Python Port + Telegram Alerts (Termux / Android friendly)

- Scans ALL Binance USDT-M Perpetual Futures (new listings are picked up automatically)
- Same logic as the Pine script (Sniper + Elite + Momentum, ATR auto SL, Slot C, Slot D flip)
- On every candle close, sends a Telegram push when a FRESH LONG / SHORT trade opens
- Tags coins that are also listed on WEEX Futures

Usage:
    python jk_bot.py                    -> run forever (alerts)
    python jk_bot.py --get-chat-id      -> print YOUR Telegram chat id (press START on your bot first)
    python jk_bot.py --test-telegram    -> send a test message
    python jk_bot.py --check BTCUSDT 1h -> print last signals (compare with your TradingView chart)
    python jk_bot.py --once             -> single scan and exit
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

# DATA_SOURCE: "weex"    = WEEX Futures candles (prices = exactly what you trade; works from GitHub Actions / US servers)
#              (WEEX API v3: /capi/v3/market/klines, symbols like BTCUSDT)
#              "binance" = Binance Futures candles (blocked on US servers, needs EU/Asia server or home network)
DATA_SOURCE = os.environ.get("DATA_SOURCE", "weex").lower()
TIMEFRAMES = ["1h", "4h"]      # any of: 15m 30m 1h 4h  (1h / 4h recommended, less noise; WEEX has no 2h)
ONLY_WEEX = False              # True = only coins that are also on WEEX Futures
MIN_24H_VOLUME_USDT = 0        # e.g. 5_000_000 to skip illiquid junk coins (0 = ALL coins)
ONLY_CRYPTO = False            # True = skip Binance TradFi perps (stocks / gold / silver)
EXCLUDE = []                   # e.g. ["USDCUSDT", "BTCDOMUSDT"]

# Alerts per engine (same as the Pine 'Alerts' group)
ALERT_SNIPER = True
ALERT_ELITE = True
ALERT_MOMENTUM = True
ALERT_SLOT_C = True            # also alert when only the Fast WVAD slot opens the trade
SHOW_LEVELS = True             # Entry / SL / TPs inside the message
MAX_SINGLE_MESSAGES = 15       # if more signals than this arrive together, rest go in one summary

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

# Data / system
LTF_LIMIT = 1000               # candles fetched per coin (1000 = weight 5, 499 = weight 2)
WORKERS = 4
DELAY_AFTER_CLOSE = 6          # seconds to wait after candle close before scanning
BASE = os.environ.get("BINANCE_BASE", "https://fapi.binance.com")
WEEX_BASE = "https://api-contract.weex.com"
ONCE_WINDOW = int(os.environ.get("ONCE_WINDOW", "1800"))   # --once: only scan candles that closed within this many seconds
SCAN_SUMMARY = os.environ.get("SCAN_SUMMARY", "0") == "1"  # send "scan finished" message even when 0 signals
STATE_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "jk_state.json")
# ============================================================

NAN = float("nan")
TF_MIN = {"1m": 1, "3m": 3, "5m": 5, "15m": 15, "30m": 30, "1h": 60, "2h": 120, "4h": 240}
ENG_NAMES = ["Sniper", "Elite", "Momentum"]
ENG_ALERT = [ALERT_SNIPER, ALERT_ELITE, ALERT_MOMENTUM]
PKT = timezone(timedelta(hours=5))

SESSION = requests.Session()
USED_W = 0
LAST_ERR = [""]          # last HTTP problem (shown in logs / Telegram)
PROBLEM = [False]        # becomes True if something went wrong -> run turns red
LOADED = [0]             # how many coins returned candles in this scan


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
        k = bisect_right(H["t"], t[i]) - 1
        p = k - 1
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


def open_trade(t, is_short, ep0, atr0, bi, mult, mn, mx):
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


def simulate(D, tfmin, sim_bars=3000):
    """Returns list of events: (bar_index, engine, runner, 'LONG'/'SHORT', ep, sl, t1, t2, t3)"""
    n = len(D["c"])
    engL, engS, invBull, invBear, fBull, fBear = compute_engines(D, tfmin)
    atr = atr_rma(D["h"], D["l"], D["c"], ATR_LEN)
    mult, mn, mx = atr_params(tfmin)
    c, h, l = D["c"], D["h"], D["l"]
    start = max(220, n - sim_bars)
    trades = {(e, r, s): Trd() for e in range(3) for r in (0, 4) for s in (0, 1)}
    events = []
    for i in range(start, n):
        ep0, atr0 = c[i - 1], atr[i - 1]
        if atr0 != atr0:
            continue
        for e in range(3):
            if not ENGINE_ON[e]:
                continue
            for r in (0, 4):
                if r == 4 and not USE_SEC:
                    continue
                A, B = trades[(e, r, 0)], trades[(e, r, 1)]
                if r == 0:
                    lT, sT = engL[e][i], engS[e][i]
                    iBull, iBear = invBull[e][i], invBear[e][i]
                else:
                    pA, pB = trades[(e, 0, 0)], trades[(e, 0, 1)]
                    lT = engL[e][i] and not (pA.act and pA.bi == i)
                    sT = engS[e][i] and not (pB.act and pB.bi == i)
                    iBull, iBear = fBull[e][i], fBear[e][i]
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
                    open_trade(A, False, ep0, atr0, i, mult, mn, mx)
                    opL = True
                if not B.act and sT and (not A.act or not USE_GATE[e] or iBear):
                    open_trade(B, True, ep0, atr0, i, mult, mn, mx)
                    opS = True
                track(A, False, h[i], l[i])
                track(B, True, h[i], l[i])
                if opL:
                    events.append((i, e, r, "LONG", A.ep, A.sl, A.t1, A.t2, A.t3))
                if opS:
                    events.append((i, e, r, "SHORT", B.ep, B.sl, B.t1, B.t2, B.t3))
    return events


def dedupe_last_bar(events, last_i):
    """Same rule as the Pine alert code: one line per engine + side (main slot first, then Fast slot)."""
    seen, out = set(), []
    for ev in events:
        i, e, r, side = ev[0], ev[1], ev[2], ev[3]
        if i != last_i or not ENG_ALERT[e] or (r == 4 and not ALERT_SLOT_C):
            continue
        if (e, side) in seen:
            continue
        seen.add((e, side))
        out.append(ev)
    return out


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


def dec_from_price(p):
    if not p or p <= 0:
        return 6
    return max(0, min(10, 4 - int(math.floor(math.log10(p)))))


def get_symbols():
    """-> {api_symbol: {"base":..., "name": "BTCUSDT", "dec": int or None}}"""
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
    return name.upper()


def fetch_klines(sym, interval, limit):
    """-> ascending list of [open_ms, o, h, l, c, volume, quote_volume] (floats) or None"""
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


def get_weex_bases():
    if DATA_SOURCE == "weex":
        return None
    try:
        data = weex_get("/capi/v3/market/exchangeInfo")
        rows = data.get("symbols") if isinstance(data, dict) else None
        return {str(x.get("baseAsset", "")).upper() for x in rows if str(x.get("quoteAsset", "")).upper() == "USDT"} if rows else None
    except Exception:
        return None


def on_weex(base, weex):
    if DATA_SOURCE == "weex":
        return True
    if not weex:
        return False
    b = base.upper()
    stripped = re.sub(r"^(1000000|10000|1000|100)", "", b)
    return b in weex or stripped in weex


HTF_CACHE = {}


def get_htf(sym, now_ts):
    boundary = int(now_ts // (HTF_MINUTES * 60)) * HTF_MINUTES * 60
    ent = HTF_CACHE.get(sym)
    if ent and ent[0] == boundary:
        return ent[1]
    kl = fetch_klines(sym, "4h" if HTF_MINUTES == 240 else "%dm" % HTF_MINUTES, 1000)
    if not kl:
        return None
    kl = [k for k in kl if int(k[0]) < boundary * 1000]
    if len(kl) < 220:
        return None
    H = build_htf(kl)
    HTF_CACHE[sym] = (boundary, H)
    return H


def load_data(sym, tf, now_ts):
    tfmin = TF_MIN[tf]
    tf_ms = tfmin * 60000
    boundary_ms = int(now_ts // (tfmin * 60)) * tfmin * 60 * 1000
    kl = fetch_klines(sym, tf, LTF_LIMIT)
    if not kl:
        return None
    kl = [k for k in kl if int(k[0]) < boundary_ms]       # closed candles only
    if len(kl) < 260 or int(kl[-1][0]) != boundary_ms - tf_ms:
        return None
    n24 = max(1, 1440 // tfmin)
    if MIN_24H_VOLUME_USDT > 0 and sum(k[6] for k in kl[-n24:]) < MIN_24H_VOLUME_USDT:
        return None
    H = get_htf(sym, now_ts)
    if not H:
        return None
    LOADED[0] += 1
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
    try:
        with open(STATE_FILE, "r") as f:
            return json.load(f)
    except Exception:
        return {}


def save_state(st):
    try:
        with open(STATE_FILE, "w") as f:
            json.dump(st, f)
    except Exception as ex:
        print("state save error:", ex)


def fmt(x, dec):
    return ("%." + str(dec) + "f") % x


def tf_label(tf):
    return tf.upper() if tf.endswith("h") else tf


def build_message(name, tf, side, evs, dec, weex_tag):
    icon = "🟢" if side == "LONG" else "🔴"
    head = "%s %s | %s.P | %s%s" % (icon, side, name, tf_label(tf), " | WEEX✅" if weex_tag else "")
    lines = [head]
    for ev in evs:
        tag = ENG_NAMES[ev[1]] + (" (Fast)" if ev[2] == 4 else "")
        if SHOW_LEVELS:
            lines.append("%s | E %s | SL %s | TP %s/%s/%s" % (tag, fmt(ev[4], dec), fmt(ev[5], dec), fmt(ev[6], dec), fmt(ev[7], dec), fmt(ev[8], dec)))
        else:
            lines.append(tag)
    return "\n".join(lines)


# ------------------------------------------------------------
# Scan
# ------------------------------------------------------------
def scan_symbol(sym, tf, now_ts):
    D = load_data(sym, tf, now_ts)
    if not D:
        return None
    ev = simulate(D, TF_MIN[tf])
    last_i = len(D["c"]) - 1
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


def scan(tf, state, weex):
    now_ts = time.time()
    try:
        syms = get_symbols()
    except RuntimeError as err:
        notify_blocked(err)
        return
    if not syms:
        print("symbol list failed: %s" % LAST_ERR[0])
        PROBLEM[0] = True
        notify_problem("symbol list failed (%s). Last error: %s" % (DATA_SOURCE, LAST_ERR[0] or "none"))
        return
    if ONLY_WEEX and weex:
        syms = {k: v for k, v in syms.items() if on_weex(v["base"], weex)}
    t0 = time.time()
    print("[%s] scanning %d coins on %s ..." % (datetime.now(PKT).strftime("%H:%M:%S"), len(syms), tf))
    found = []
    LOADED[0] = 0
    with ThreadPoolExecutor(max_workers=WORKERS) as ex:
        futs = [ex.submit(scan_symbol, s, tf, now_ts) for s in syms]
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
        dec = info["dec"] if info["dec"] is not None else dec_from_price(last_close)
        for side in ("LONG", "SHORT"):
            se = [e for e in evs if e[3] == side]
            if not se:
                continue
            key = "%s|%s|%s" % (sym, tf, side)
            if state.get(key) == bar_t:
                continue
            state[key] = bar_t
            msgs.append(build_message(info["name"], tf, side, se, dec, on_weex(info["base"], weex)))
    save_state(state)
    print("done in %ds, %d fresh signals" % (time.time() - t0, len(msgs)))
    if SCAN_SUMMARY:
        tg_send("ℹ️ Scan done (%s, %s): %d coins checked, %d fresh signals." % (tf_label(tf), DATA_SOURCE, len(syms), len(msgs)))
    for m in msgs[:MAX_SINGLE_MESSAGES]:
        tg_send(m)
        time.sleep(1.1)
    if len(msgs) > MAX_SINGLE_MESSAGES:
        rest = msgs[MAX_SINGLE_MESSAGES:]
        short = [m.split("\n")[0] for m in rest]
        tg_send("➕ %d more signals (%s):\n%s" % (len(rest), tf_label(tf), "\n".join(short[:60])))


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


def run_forever(once=False):
    if once and not ((TELEGRAM_TOKEN and TELEGRAM_CHAT_ID) or NTFY_TOPIC):
        print("ERROR: TELEGRAM_TOKEN / CHAT_ID are empty. Check the GitHub Secrets names (exact spelling).")
        sys.exit(1)
    state = load_state()
    weex = get_weex_bases()
    weex_ts = time.time()
    if DATA_SOURCE != "weex":
        print("WEEX list:", "OK (%d coins)" % len(weex) if weex else "not available (tags disabled)")
    if not once:
        tg_send("✅ JK Signal Bot started | TF: %s | source: %s" % (", ".join(tf_label(x) for x in TIMEFRAMES), DATA_SOURCE))
    last = {tf: 0 for tf in TIMEFRAMES}
    while True:
        try:
            now = time.time()
            if now - weex_ts > 6 * 3600:
                weex = get_weex_bases() or weex
                weex_ts = now
            for tf in TIMEFRAMES:
                period = TF_MIN[tf] * 60
                boundary = int(now // period) * period
                if once and now - boundary > ONCE_WINDOW:
                    continue                      # this candle closed too long ago (or not yet) - skip
                if boundary > last[tf] and now >= boundary + DELAY_AFTER_CLOSE:
                    scan(tf, state, weex)
                    last[tf] = boundary
            if once:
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
    D = load_data(sym, tf, now_ts)
    if not D:
        print("could not load data")
        return
    ev = simulate(D, TF_MIN[tf])
    print("Last signals for %s %s (time = candle OPEN time, UTC+5 like your chart):" % (sym, tf))
    for e in ev[-25:]:
        dt = datetime.fromtimestamp(D["t"][e[0]] / 1000, PKT).strftime("%Y-%m-%d %H:%M")
        print("%s | %-5s | %-8s%s | E %.6g SL %.6g TP %.6g/%.6g/%.6g" % (
            dt, e[3], ENG_NAMES[e[1]], " (Fast)" if e[2] == 4 else "       ", e[4], e[5], e[6], e[7], e[8]))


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
    elif a and a[0] == "--check" and len(a) >= 3:
        check(a[1].upper(), a[2].lower())
    elif a and a[0] == "--once":
        run_forever(once=True)
    else:
        start_health_server()
        run_forever()
