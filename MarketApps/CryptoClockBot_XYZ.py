"""
Kalshi 15-Minute Crypto Up/Down Auto-Trader -- Time-Phased Scale Version
--------------------------------------------------------------------------
Strategy:
  - Scan all open 15-minute crypto up/down markets.
  - Each 15-min window is split into three 5-minute segments (first5 / middle5 /
    last5), each with its own buy range, stop-loss, and limit-sell (take-profit),
    defined in TIME_SEGMENTS. As the window ages, the acceptable buy price climbs
    (price naturally drifts toward resolution as time runs out), and so do the
    stop-loss and take-profit targets.
  - When mid-price falls inside the CURRENT segment's buy range (and the spread
    is tight enough), market-buy contracts sized at sqrt(available_balance_dollars).
  - Whichever segment was active at entry has its stop/limit LOCKED IN for that
    position -- they don't shift if the window rolls into a later segment while
    still held.
  - Sell (market) if price drops below the locked-in stop, or take profit if
    price reaches the locked-in limit-sell. Otherwise hold to settlement.
  - Repeats continuously.

Setup:
  pip install requests cryptography  (in Pydroid3: use the pip console)
  1. openssl genrsa -out kalshi_private_key.pem 4096
  2. openssl rsa -in kalshi_private_key.pem -pubout -out kalshi_public_key.pem
  3. Kalshi.com -> Settings -> API Keys -> upload the public key -> copy the API Key ID
  4. Fill in API_KEY_ID and PRIVATE_KEY_PATH below.

IMPORTANT: Run with DRY_RUN = True first. Watch the logs for at least
a few full 15-min cycles before flipping it to live orders.
"""

import time
import os
import atexit
import threading
import base64
import json
import math
import logging
import sys
import uuid
import statistics
from collections import deque
from zoneinfo import ZoneInfo
from datetime import datetime, timezone, timedelta

import requests
from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric import padding

# ----------------------------- CONFIG ---------------------------------

API_KEY_ID = "YourKalshiKeyID"

# On Android/Pydroid3, os.getcwd() at launch can be either the storage root
# OR already '/storage/emulated/0/++MarketApps', depending on which folder
# Pydroid3 was browsing when the script was run. Building the path with a
# plain os.path.join(os.getcwd(), '++MarketApps', ...) doubles the folder
# in the latter case (++MarketApps/++MarketApps/...). This normalizes either
# starting point to the same base dir.
_cwd = os.getcwd()
BASE_DIR = _cwd if os.path.basename(_cwd) == '++MarketApps/reports/_Keys' else os.path.join(_cwd, '++MarketApps/reports/_Keys')

PRIVATE_KEY_PATH = os.path.join(BASE_DIR, 'YourKalshiKey.txt')
BASE_URL = "https://api.elections.kalshi.com"

REPORTS_DIR = os.path.join(os.path.dirname(BASE_DIR), 'CryptoClocks')  # session trade-log JSON output
# NOTE: Kalshi renamed their production host from trading-api.kalshi.com to
# api.elections.kalshi.com (mid-2026). Despite the "elections" name, this
# host serves ALL markets, not just election markets.
#
# Also worth knowing: the order endpoint used below (/trade-api/v2/portfolio/orders)
# is Kalshi's legacy order endpoint and is being deprecated in favor of
# /trade-api/v2/portfolio/events/orders, which uses a different request shape
# (side: "bid"/"ask" instead of "yes"/"no", dollar-string prices instead of
# integer cents, and a required client_order_id). The legacy endpoint still
# works as of this writing, but if you start getting errors on order placement
# specifically, that migration is the first thing to check.

# Series prefixes to scan for 15-min up/down crypto markets.
# Kalshi's naming changes over time -- run discover_crypto_series() once
# (see bottom of file) to confirm these before trusting them.


#FULL_CANDIDATE_SERIES = ["KXBNB15M", "KXBTC15M", "KXDOGE15M", "KXETH15M", "KXHYPE15M", "KXNEAR15M", "KXSOL15M", "KXXRP15M", "KXZEC15M"]

# Known-good full series list -- also doubles as the whitelist any custom list
# gets validated against below, and the fallback when no custom list is found.
_DEFAULT_CANDIDATE_SERIES = ["KXBNB15M", "KXBTC15M", "KXDOGE15M", 
                                           "KXETH15M", "KXHYPE15M", "KXNEAR15M", 
                                           "KXSOL15M", "KXXRP15M", "KXZEC15M"]

# ForecastTables7777's CBotRun press writes whatever ticker subset was in its
# alphabetized ticker box to this file, right alongside this script.
_TICKERS_JSON_PATH = os.path.join(BASE_DIR, 'cbot_tickers.json')

def _load_candidate_series():
    """
    Reads cbot_tickers.json (written by ForecastTables7777 on CBotRun) for the
    series to trade this run. Falls back to the full default list if the file
    is missing, unreadable, not a JSON list, or ends up with nothing left
    after validation -- so a bad/stale file can never leave CANDIDATE_SERIES
    empty or trading something unrecognized.
    """
    try:
        with open(_TICKERS_JSON_PATH, 'r') as f:
            data = json.load(f)
    except (FileNotFoundError, json.JSONDecodeError, OSError) as e:
        print(f"[cbot_tickers.json] not found or unreadable ({e}) -- using full default series list.")
        return list(_DEFAULT_CANDIDATE_SERIES)
    if not isinstance(data, list):
        print("[cbot_tickers.json] unexpected format (expected a JSON list) -- using full default series list.")
        return list(_DEFAULT_CANDIDATE_SERIES)
    validated = [s for s in data if s in _DEFAULT_CANDIDATE_SERIES]
    if not validated:
        print("[cbot_tickers.json] contained no recognized series -- using full default series list.")
        return list(_DEFAULT_CANDIDATE_SERIES)
    return validated

CANDIDATE_SERIES = _load_candidate_series()
print(f"Trading series this run: {CANDIDATE_SERIES}\n\n\n")


WINDOW_SECONDS = 15 * 60  # each market's total lifetime, open -> close

# Time-phased strategy: each 15-min market window is split into three 5-minute
# segments (measured by ELAPSED time since the window opened, i.e. 900 - secs_left).
# Whichever segment the window is currently in when an entry fires determines the
# buy range, stop-loss, and limit-sell (take-profit) used for that trade. Once a
# position is opened its stop/limit are LOCKED to the segment it was entered in --
# they do not change if the window rolls into the next segment while still held.
#
# elapsed_min / elapsed_max are in seconds, measured from window open.

# ClockMode is now determined automatically PER TICKER, PER WINDOW by
# determine_clock_mode() (see CLOCK MODE AUTO-SWITCH section below), based on
# a 60-period CCI computed from 5-minute bars -- see CCI_PINNED_BAND_MIN/MAX
# for the rising/falling band that counts as Pinned (Mode 0) vs Choppy (Mode 1).
# MANUAL_CLOCK_MODE_OVERRIDE lets you force a fixed mode for all windows (0, 1)
# or leave it None for full automation.
MANUAL_CLOCK_MODE_OVERRIDE = None   # None = auto | 0 = force Pinned | 1 = force Choppy | 2 = force SuperChoppy
DEFAULT_CLOCK_MODE = 1  # fallback mode if the 5m-bar fetch fails for a cycle

# Optional: 4-period Chaikin Money Flow (CMF) directional bias, Pinned (Mode 0)
# windows only. When enabled, takes the CMF value already computed in mode_detail
# (see determine_clock_mode / cmf_bias) at window-open and additionally restricts
# which side is allowed to enter for that window's whole lifetime:
#   CMF > 0.05 (positive money flow)  -> Up entries only
#   CMF < -0.05 (negative money flow) -> Down entries only
#   -0.05 <= CMF <= 0.05 (flat)       -> no money-flow edge -- the window is
#                                        reclassified as Choppy (Mode 1) for its
#                                        whole lifetime instead of staying Pinned,
#                                        so entries fall back to Choppy's
#                                        regression-only gating (no CMF filter)
# This is a FILTER on top of the existing regression entry gate, not a replacement --
# a side still also has to pass reg_dir_buy to trigger. Computed at window-open (same
# call, same 5m-bar snapshot as ClockMode itself) and then re-computed alongside
# ClockMode at each mid-window bar-close refresh (see REFRESH_ELAPSED_MARKS) rather
# than held fixed all 15 minutes. Once a position is open its own stop/limit stay
# locked to the segment it entered in regardless of a later mode/bias change. No
# effect on Choppy (Mode 1) windows.
ENABLE_CMF_BIAS = True

SEGMENTS_MODE0 = [  # Pinned / Stable -- price boxed inside yesterday's S1..R1 band
    {"label": "first5p",
    "elapsed_min": 0.35,
    "elapsed_max": 4.65 * 60,
    "buy_min": 33,
    "buy_max": 43,
    "stop": 20, # static stop
    "limit_sell": 53,},
    {"label": "middle5p",
    "elapsed_min": 5.35 * 60,
    "elapsed_max": 9.65 * 60,
    "buy_min": 43,
    "buy_max": 53,
    "stop": 30, #static stop
    "limit_sell": 63,},
    {"label": "last5p",
    "elapsed_min": 10.35 * 60,
    "elapsed_max": 13.65 * 60,
    "buy_min": 53,
    "buy_max": 63,
    "stop": 40, #static stop
    "limit_sell": 73,},]

SEGMENTS_MODE1 = [  # On The Move / Choppy -- price has broken outside S1..R1
    {"label": "first5c",
    "elapsed_min": 0,
    "elapsed_max": 0,
    "buy_min": 0,
    "buy_max": 0,
    "stop": 0, # static stop
    "limit_sell": 0,},
    {"label": "middle5c",
    "elapsed_min": 0,
    "elapsed_max": 0,
    "buy_min": 0,
    "buy_max": 0,
    "stop": 0, #static stop
    "limit_sell": 0,},
    {"label": "last5c",
    "elapsed_min": 11.20 * 60,
    "elapsed_max": 15.00 * 60,
    "buy_min": 73,
    "buy_max": 83,
    "stop": 54, #static stop
    "limit_sell": 99,},]

SEGMENTS_MODE2 = [  # SuperChoppy -- |CCI(60)| > CCI_SUPERCHOPPY_THRESHOLD
    {"label": "first5s",
    "elapsed_min": 0*60,
    "elapsed_max": 5.00*60,
    "buy_min": 19,
    "buy_max": 25,
    "stop": 13, # static stop -- dead segment, same as first5c/middle5c (no entries)
    "limit_sell": 38,},
    {"label": "middle5s",
    "elapsed_min": 5.00*60,
    "elapsed_max": 10.00*60,
    "buy_min": 23,
    "buy_max": 28,
    "stop": 18, #static stop -- dead segment
    "limit_sell": 38,},
    {"label": "last5s",
    "elapsed_min": 10.00 * 60,
    "elapsed_max": 13.50 * 60,
    "buy_min": 28,
    "buy_max": 33,
    "stop": 22, #static stop
    "limit_sell": 43,},]

# Per-mode behavior flags:
#  - regression_buy:  gate new entries on the multi-period regression direction filter
#  - regression_sell: let a regression flip trigger an early TREND STOP exit on an
#                      open position (independent of buy gating -- Mode 1 uses
#                      regression to pick entries but NOT to bail out of them)
#  - dynamic_stop:    compute_stop_cents averages entry price w/ buy_min-1 instead
#                      of using the segment's fixed 'stop'
MODE_CONFIG = {
    0: {"label": "Pinned",  "segments": SEGMENTS_MODE0, "regression_buy": True,  "regression_sell": True,  "dynamic_stop": False},
    1: {"label": "Choppy",  "segments": SEGMENTS_MODE1, "regression_buy": True, "regression_sell": True, "dynamic_stop": False},
    2: {"label": "SuperChoppy", "segments": SEGMENTS_MODE2, "regression_buy": True, "regression_sell": True, "dynamic_stop": False},
}

MAX_ENTRY_SPREAD_CENTS = 5  # skip entry if bid/ask spread is wider than this (volatility/liquidity filter)
MAX_DAILY_LOSS_PCT = 25   # stop opening new positions once paper balance drops this % below session start
POLL_SECONDS = 0.1    # how often to check prices
HEARTBEAT_EVERY_N_TICKS = 20  # on quiet cycles (nothing happened), only print a heartbeat this often
MIN_CONTRACTS = 1
MAX_CONTRACTS = 500       # hard ceiling regardless of sqrt(balance) result

DRY_RUN = True            # <-- flip to False only after you trust the logs

# --- Multi-period regression direction filter (yes_mid, no extra network calls) ---
# For each poll cycle, fits a least-squares line through the last N samples of
# yes_mid for N in the active REGRESSION_PERIODS set, then averages those slopes.
# Positive average slope = mid is trending up (favors an Up/yes buy), negative =
# trending down (favors a Down/no buy). Small slopes near zero are treated as
# "flat" (no trade) rather than picking a direction on noise.
#
# The period set now varies by which THIRD of the 15-min window (elapsed time,
# same clock as the SEGMENTS_MODE* time-phased entry logic) the window is
# currently in. Early in the window there's more history available and more
# time left to ride a trend, so First uses longer/more windows for a smoother
# (slower-to-react) signal. Late in the window there's less runway left, so
# Third uses only short/fast windows for a quicker-to-react signal.
First_REGRESSION_PERIODS = (5, 8, 13, 21)   # elapsed 0-5min
Second_REGRESSION_PERIODS = (3, 5, 8, 13)          # elapsed 5-10min
Third_REGRESSION_PERIODS = (2, 3, 5, 8)                   # elapsed 10-15min

REGRESSION_PERIODS_BY_THIRD = {
    1: First_REGRESSION_PERIODS,
    2: Second_REGRESSION_PERIODS,
    3: Third_REGRESSION_PERIODS,
}
# Deque needs to hold enough samples for whichever third's longest window is
# biggest overall (First's 55), even while a different third's shorter set is
# actually in use.
REGRESSION_HISTORY_LEN = max(max(periods) for periods in REGRESSION_PERIODS_BY_THIRD.values())
# Two independent flat-zone thresholds, not one shared value: |avg slope| below
# each counts as "flat" for that purpose. SELL (trend-stop exit) is intentionally
# a BIGGER threshold than BUY (entry gating) -- only bail on an open position once
# the mid is genuinely reversing hard (~4c/sample or steeper), not on every small
# wobble. BUY stays more sensitive since committing fresh money wants a clearer signal.
# BUY (entry gating) is now time-phased too, reusing the SAME seg boundaries
# SELL uses below (first5/middle5/last5, from SEGMENTS_MODE0/1 -- 6/5/4min, NOT
# even thirds). Same rationale as SELL's phasing: more runway left early can
# tolerate a more patient (wider) threshold before committing fresh money, less
# runway left late wants a quicker (narrower) read on a decisive slope.
REGRESSION_FLAT_BUY_CENTS_PER_SAMPLE = {
    "first5p":  0.30,   
    "middle5p": 0.25,   
    "last5p":   0.20,   
    "first5c":  0.00,   
    "middle5c": 0.00,   
    "last5c":   0.35,   
    "first5s":  0.20,  
    "middle5s": 0.18, 
    "last5s":   0.16,   
}
DEFAULT_REGRESSION_FLAT_BUY = REGRESSION_FLAT_BUY_CENTS_PER_SAMPLE["middle5p"]  # fallback when seg is None
# SELL (trend-stop exit) is now time-phased, reusing the SAME first5/middle5/last5
# segment boundaries as SEGMENTS_MODE0/1 (6/5/4min, not even thirds) rather than a
# single flat number. Early in the window there's still plenty of time for a wobble
# to resolve back in the position's favor, so the threshold is WIDER (more patient,
# harder to spook out). Late in the window there's little runway left before the
# 15-min market settles, so the threshold is NARROWER (quicker to bail on any real
# reversal). Falls back to DEFAULT_REGRESSION_FLAT_SELL if elapsed time doesn't map
# to any segment (e.g. window just closed, or a Mode 1 gap segment with 0-width
# elapsed range). classify_slope_direction relies on the sign of these values being
# POSITIVE -- do not flip them negative, see note below.
REGRESSION_FLAT_SELL_CENTS_PER_SAMPLE = {
    "first5p":  1.00,   
    "middle5p": 0.65,   
    "last5p":   0.45,   
    "first5c":  0.00, 
    "middle5c": 0.00,   
    "last5c":   0.70,   
    "first5s":  0.30,   
    "middle5s": 0.35,   
    "last5s":   0.40,   
}
DEFAULT_REGRESSION_FLAT_SELL = REGRESSION_FLAT_SELL_CENTS_PER_SAMPLE["middle5p"]  # fallback when seg is None
# classify_slope_direction relies on the sign: it compares avg_slope > threshold for "up"
# and avg_slope < -threshold for "down". A negative threshold here silently breaks that
# symmetry and biases the classifier toward "up" almost unconditionally -- do not flip this sign.

# --- Per-segment position-size allocation (replaces your 3x3 allocation_matrix idea) ---
# position_size() spends balance_dollars ** ALLOCATION_EXPONENT[seg_label] dollars on
# entry (see position_size below). This is a straight generalization of the OLD fixed
# behavior, which was always sqrt(balance) -- i.e. exponent 0.5 everywhere. Keyed by
# segment label (same "first5p"/"middle5c"/"last5s"-style keys as the REGRESSION_FLAT_*
# tables above) instead of a [pinned/choppy/superchoppy] x [first/middle/last] matrix --
# same 3x3 shape, but this avoids row/col index mixups and reuses a lookup pattern
# already used elsewhere in this file.
#   0.5  = spend sqrt(balance) dollars (the original, unscaled default)
#   0.33 = spend balance**(1/3) dollars -- a smaller, more conservative stake
#   0.0  = spend 0 -- position_size() special-cases this to return 0 contracts
#          outright (balance**0 == 1 would otherwise mean "always bet exactly
#          $1", which isn't what "no allocation" should mean). In practice this
#          is moot for first5c/middle5c/first5s/middle5s since those segments
#          are already dead (buy_min == buy_max == 0, so they never trigger an
#          entry to size in the first place) -- the 0.0 here is just making
#          that existing fact explicit in the allocation table too.
ALLOCATION_EXPONENT = {
    "first5p":  0.20,
    "middle5p": 0.30,
    "last5p":   0.35,
    "first5c":  0.05,
    "middle5c": 0.05,
    "last5c":   0.40,
    "first5s":  0.35,
    "middle5s": 0.30,
    "last5s":   0.25,
}
DEFAULT_ALLOCATION_EXPONENT = 0.40  # fallback when seg is None -- matches the old unconditional sqrt(balance)

# --- Clock mode auto-switch: 5-min CCI(60) / CMF(4) per crypto ---
# (No on-disk cache anymore -- unlike the old daily pivot, this is cheap enough
# to just recompute from a single 5m-bar fetch each cycle. See determine_clock_mode.)

# Kalshi asset symbol -> Yahoo Finance ticker. HYPE is a newer listing with a
# numeric suffix on Yahoo rather than the plain "HYPE-USD" you'd expect.

ASSET_TO_YAHOO = {
    "BNB": "BNB-USD",
    "BTC": "BTC-USD",
    "DOGE": "DOGE-USD",
    "ETH": "ETH-USD",
    "HYPE": "HYPE32196-USD",
    "NEAR": "NEAR-USD",
    "SOL": "SOL-USD",
    "XRP": "XRP-USD",
    "ZEC": "ZEC-USD",}

# If True, each position's stop is computed at entry as the average of the price actually
# paid and (segment buy_min - 1c), instead of using the segment's fixed 'stop' value.
# Paying near buy_min -> tighter stop close to the entry price. Paying near buy_max ->
# looser stop, since it's still being pulled toward the same buy_min-1 anchor from farther away.

log = logging.getLogger("kalshi_bot")

# Quiet window (see ENTER key handling in run()): a single Enter press mutes
# routine log lines on-screen for ENTER_QUIET_WINDOW_SECONDS. Trade activity
# (entries, stop, trend stop, limit sell, settlement) and the control messages
# about the quiet window itself are tagged extra={"quiet_exempt": True} and
# always show. A second Enter press within the window confirms a full shutdown.
ENTER_QUIET_WINDOW_SECONDS = 60
_quiet_state = {"until": None}  # epoch seconds the current quiet window ends, or None

class _FlushingStreamHandler(logging.StreamHandler):
    def emit(self, record):
        super().emit(record)
        self.flush()

class _TickAwareFormatter(logging.Formatter):
    """Normal log lines get the full date+time stamp. Lines marked as
    ticks (extra={'tick': True}) only show the time, no date. Lines marked
    with extra={'lead_text': '<PHRASE>'} instead render as
    '<PHRASE> <date/time> <rest of message>' -- e.g. 'Stop triggered on
    BTC15M' up front, then the timestamp, then the details."""
    def formatTime(self, record, datefmt=None):
        if getattr(record, "tick", False):
            return datetime.fromtimestamp(record.created).strftime("%I:%M:%S %p")
        return super().formatTime(record, datefmt)

    def format(self, record):
        lead_text = getattr(record, "lead_text", None)
        if lead_text:
            ts = datetime.fromtimestamp(record.created).strftime("%B-%d-%Y %I:%M:%S %p")
            text = f"{lead_text} {ts} {record.getMessage()}"
            if record.exc_info:
                text = text + "\n" + self.formatException(record.exc_info)
            return text
        return super().format(record)

class _QuietWindowFilter(logging.Filter):
    """While a quiet window is active, suppresses routine log lines but always
    lets through trade activity (entries, stops, limit sells, settlements) and
    the quiet-window control messages (both marked with extra={'quiet_exempt': True})."""
    def filter(self, record):
        until = _quiet_state["until"]
        if until is None or time.time() >= until:
            return True  # no active quiet window -- show everything
        return getattr(record, "quiet_exempt", False)

for _h in log.handlers:
    log.removeHandler(_h)
_handler = _FlushingStreamHandler(sys.stdout)
_handler.setFormatter(_TickAwareFormatter("%(asctime)s %(message)s", datefmt="%B-%d-%Y %I:%M:%S %p"))
_handler.addFilter(_QuietWindowFilter())
log.addHandler(_handler)
log.setLevel(logging.INFO)
log.propagate = False


# --------------------------- KALSHI CLIENT ------------------------------

class KalshiClient:
    def __init__(self, api_key_id, private_key_path):
        self.api_key_id = api_key_id
        with open(private_key_path, "rb") as f:
            self.private_key = serialization.load_pem_private_key(f.read(), password=None)
        self.session = requests.Session()
        self.rate_limit_hit_count = 0  # tallied across the whole session, surfaced in the end-of-session report

    def _sign(self, method, path):
        timestamp = str(int(time.time() * 1000))
        message = f"{timestamp}{method}{path}".encode()
        signature = self.private_key.sign(
            message,
            padding.PSS(mgf=padding.MGF1(hashes.SHA256()), salt_length=padding.PSS.MAX_LENGTH),
            hashes.SHA256(),
        )
        return {
            "KALSHI-ACCESS-KEY": self.api_key_id,
            "KALSHI-ACCESS-TIMESTAMP": timestamp,
            "KALSHI-ACCESS-SIGNATURE": base64.b64encode(signature).decode(),
            "Content-Type": "application/json",
        }

    def _request(self, method, path, params=None, body=None, retries=3):
        url = f"{BASE_URL}{path}"
        for attempt in range(retries):
            headers = self._sign(method, path)
            resp = self.session.request(method, url, headers=headers, params=params, json=body, timeout=15)
            if resp.status_code == 429:
                self.rate_limit_hit_count += 1
                wait = 2 ** attempt
                log.warning(f"Rate limited, backing off {wait}s (session total: {self.rate_limit_hit_count})")
                time.sleep(wait)
                continue
            if resp.status_code >= 500:
                wait = 2 ** attempt
                log.warning(f"Server error {resp.status_code}, retrying in {wait}s")
                time.sleep(wait)
                continue
            if resp.status_code >= 400:
                log.error(f"API error {resp.status_code}: {resp.text}")
                resp.raise_for_status()
            return resp.json()
        raise RuntimeError(f"Failed {method} {path} after {retries} retries")

    def list_events(self, series_ticker=None, status="open"):
        path = "/trade-api/v2/events"
        params = {"status": status}
        if series_ticker:
            params["series_ticker"] = series_ticker
        return self._request("GET", path, params=params).get("events", [])

    def list_markets(self, series_ticker=None, status="open", limit=100):
        path = "/trade-api/v2/markets"
        params = {"status": status, "limit": limit}
        if series_ticker:
            params["series_ticker"] = series_ticker
        return self._request("GET", path, params=params).get("markets", [])

    def get_market(self, ticker):
        path = f"/trade-api/v2/markets/{ticker}"
        return self._request("GET", path)["market"]

    def get_balance(self):
        path = "/trade-api/v2/portfolio/balance"
        data = self._request("GET", path)
        if "balance_dollars" in data:
            return float(data["balance_dollars"])
        return data["balance"] / 100.0  # cents -> dollars

    def get_positions(self):
        path = "/trade-api/v2/portfolio/positions"
        return self._request("GET", path).get("market_positions", [])

    def place_market_order(self, ticker, action, side, count, ref_price_cents):
        """
        Emulates a market order via Kalshi's V2 event-market order endpoint, which
        (unlike the deprecated legacy endpoint) requires an explicit price and only
        has a single YES-leg order book.

        Mapping (per Kalshi docs -- "selling YES is economically equivalent to
        buying NO at 1 - price"):
          buy  YES -> side="bid",  price = ref_price
          sell YES -> side="ask",  price = ref_price
          buy  NO  -> side="ask",  price = 1 - ref_price
          sell NO  -> side="bid",  price = 1 - ref_price

        ref_price_cents should be the current ask (for a buy) or current bid (for a
        sell) of whichever side (yes/no) you're trading -- i.e. the honest price you'd
        actually transact at. A small aggressive buffer is added so the limit order
        is marketable, then submitted immediate_or_cancel to behave like a market order.
        """
        BUFFER_CENTS = 3

        if side == "yes":
            if action == "buy":
                book_side, price_cents = "bid", min(99, ref_price_cents + BUFFER_CENTS)
            else:
                book_side, price_cents = "ask", max(1, ref_price_cents - BUFFER_CENTS)
        else:  # side == "no" -> convert to the YES-leg equivalent
            yes_equiv_cents = 100 - ref_price_cents
            if action == "buy":
                book_side, price_cents = "ask", max(1, yes_equiv_cents - BUFFER_CENTS)
            else:
                book_side, price_cents = "bid", min(99, yes_equiv_cents + BUFFER_CENTS)

        body = {
            "ticker": ticker,
            "client_order_id": str(uuid.uuid4()),
            "side": book_side,
            "count": f"{count:.2f}",
            "price": f"{price_cents/100:.2f}",
            "time_in_force": "immediate_or_cancel",
        }
        if DRY_RUN:
            log.info(f"\n[DRY RUN] Would place V2 order: {body}\n")
            return {"order_id": "dry-run", "status": "simulated"}
        path = "/trade-api/v2/portfolio/events/orders"
        return self._request("POST", path, body=body)


# ------------------------------ STRATEGY --------------------------------

def to_cents(dollar_str):
    """Kalshi now returns prices as fixed-point dollar strings (e.g. '0.4200')
    instead of integer cents. Convert to cents (int) for threshold comparisons."""
    if dollar_str is None:
        return None
    try:
        return round(float(dollar_str) * 100)
    except (TypeError, ValueError):
        return None


def display_ticker(ticker):
    """Shorten to just the base symbol, e.g. 'KXBTC15M-26JUL222315-15' -> 'BTC15M'."""
    t = ticker[2:] if ticker.startswith("KX") else ticker
    return t.split("-")[0]


def asset_symbol(ticker):
    """Extract the crypto symbol, e.g. 'KXBTC15M-...' -> 'BTC'."""
    dt = display_ticker(ticker)  # e.g. 'BTC15M'
    for suffix in ("15M",):
        if dt.endswith(suffix):
            return dt[: -len(suffix)]
    return dt


def format_money(x):
    sign = "+" if x >= 0 else "-"
    return f"{sign}${abs(x):.2f}"


def parse_iso(ts):
    """Parse Kalshi's ISO 8601 timestamps (e.g. '2026-07-22T21:15:00Z') into
    a timezone-aware datetime."""
    if ts is None:
        return None
    try:
        return datetime.fromisoformat(ts.replace("Z", "+00:00"))
    except (TypeError, ValueError):
        return None


def seconds_remaining(market):
    """Seconds until this market's close_time. None if unavailable."""
    close_dt = parse_iso(market.get("close_time"))
    if close_dt is None:
        return None
    return (close_dt - datetime.now(timezone.utc)).total_seconds()


def elapsed_seconds(secs_left):
    """Seconds since the window opened, derived from time remaining.
    Assumes a fixed WINDOW_SECONDS-length window (true for these 15-min markets)."""
    if secs_left is None:
        return None
    return WINDOW_SECONDS - secs_left


def current_segment(secs_left, segments):
    """Returns the dict (from the given segments list -- SEGMENTS_MODE0 or
    SEGMENTS_MODE1, whichever the window's clock mode selected) matching the
    current point in the window, or None if secs_left is unavailable / outside
    the window entirely."""
    elapsed = elapsed_seconds(secs_left)
    if elapsed is None or elapsed < 0:
        return None
    for seg in segments:
        if seg["elapsed_min"] <= elapsed < seg["elapsed_max"]:
            return seg
    # elapsed >= last segment's max (e.g. window already closed) -> no segment
    return None


def linreg_slope(values):
    """Least-squares slope of values against evenly-spaced x = 0..n-1 (one unit
    per poll cycle). Units: cents per sample. Returns 0.0 for <2 points."""
    n = len(values)
    if n < 2:
        return 0.0
    x_mean = (n - 1) / 2
    y_mean = statistics.mean(values)
    num = sum((x - x_mean) * (y - y_mean) for x, y in enumerate(values))
    den = sum((x - x_mean) ** 2 for x in range(n))
    return num / den if den else 0.0


def regression_periods_for_elapsed(elapsed):
    """Picks which of the three REGRESSION_PERIODS sets applies, based on
    elapsed seconds since the window opened (same elapsed clock current_segment
    uses). Splits the WINDOW_SECONDS window into three equal thirds. Falls back
    to First_REGRESSION_PERIODS if elapsed is unavailable/out of range."""
    if elapsed is None or elapsed < 0:
        return First_REGRESSION_PERIODS
    third = WINDOW_SECONDS / 3
    if elapsed < third:
        return First_REGRESSION_PERIODS
    elif elapsed < 2 * third:
        return Second_REGRESSION_PERIODS
    else:
        return Third_REGRESSION_PERIODS


def regression_avg_slope(history, periods):
    """Averages the least-squares slope of the last N yes_mid samples for each
    N in `periods` (one of the REGRESSION_PERIODS_BY_THIRD sets, chosen by
    regression_periods_for_elapsed). Units: cents per sample. Returns None if
    there's not enough history yet for THIS set's longest window (this is the
    raw number; classify_slope_direction turns it into 'up'/'down'/'flat'
    against a chosen flat-zone threshold)."""
    if len(history) < max(periods):
        return None
    hist = list(history)
    slopes = [linreg_slope(hist[-n:]) for n in periods]
    return statistics.mean(slopes)


def classify_slope_direction(avg_slope, flat_threshold):
    """Turns a raw avg_slope (from regression_avg_slope) into 'up'/'down'/'flat'
    against the given flat-zone threshold. Returns None if avg_slope is None."""
    if avg_slope is None:
        return None
    if avg_slope > flat_threshold:
        return "up"
    if avg_slope < -flat_threshold:
        return "down"
    return "flat"


def regression_flat_buy_for_segment(seg):
    """Looks up the time-phased BUY flat-zone threshold for the current entry
    segment (first5/middle5/last5, from SEGMENTS_MODE0/1 -- see
    REGRESSION_FLAT_BUY_CENTS_PER_SAMPLE). Falls back to
    DEFAULT_REGRESSION_FLAT_BUY if seg is None (elapsed time outside any
    segment's range) or its label isn't in the table."""
    if seg is None:
        return DEFAULT_REGRESSION_FLAT_BUY
    return REGRESSION_FLAT_BUY_CENTS_PER_SAMPLE.get(seg["label"], DEFAULT_REGRESSION_FLAT_BUY)


def regression_flat_sell_for_segment(seg):
    """Looks up the time-phased SELL flat-zone threshold for the current entry
    segment (first5/middle5/last5, from SEGMENTS_MODE0/1 -- see
    REGRESSION_FLAT_SELL_CENTS_PER_SAMPLE). Falls back to
    DEFAULT_REGRESSION_FLAT_SELL if seg is None (elapsed time outside any
    segment's range) or its label isn't in the table."""
    if seg is None:
        return DEFAULT_REGRESSION_FLAT_SELL
    return REGRESSION_FLAT_SELL_CENTS_PER_SAMPLE.get(seg["label"], DEFAULT_REGRESSION_FLAT_SELL)


# ------------------------- CLOCK MODE AUTO-SWITCH --------------------------
# Pulls 5-minute bars from Yahoo Finance and computes two indicators:
#   - 60-period CCI (Commodity Channel Index)  -> Pinned (Mode 0) vs Choppy
#     (Mode 1) classification
#   - 4-period Chaikin Money Flow (CMF)        -> directional bet-preference
#     bias (replaces the old daily-pivot / Barchart SD-band / S-R-proximity
#     system entirely -- no daily caching, no cross-timeframe reconciliation).
#
# DIRECTION (current definition): Pinned is now a narrow, directional band --
# CCI(60) between CCI_PINNED_BAND_MIN and CCI_PINNED_BAND_MAX (77..97) while
# CCI is RISING, or between -97..-77 while CCI is FALLING (i.e. approaching the
# +-90ish extreme from the near side, still moving toward it). Everything else
# -- including once CCI is past 97/-97, moving away from the band, or sitting
# in the calm middle -- is Choppy. See CCI_PINNED_BAND_MIN/MAX below.

_YAHOO_HEADERS = {
    'User-Agent': (
        'Mozilla/5.0 (Windows NT 10.0; Win64; x64) '
        'AppleWebKit/537.36 (KHTML, like Gecko) '
        'Chrome/124.0.0.0 Safari/537.36'
    ),
    'Accept': 'application/json, text/plain, */*',
    'Accept-Language': 'en-US,en;q=0.9',
    'Referer': 'https://finance.yahoo.com/',
}
_yahoo_session = requests.Session()
_yahoo_session.headers.update(_YAHOO_HEADERS)


CCI_PERIOD = 60
# Pinned = CCI(60) inside [CCI_PINNED_BAND_MIN, CCI_PINNED_BAND_MAX] and RISING,
# OR inside [-CCI_PINNED_BAND_MAX, -CCI_PINNED_BAND_MIN] and FALLING (i.e.
# approaching the +-90ish extreme from the near side, still headed toward it).
# "Rising"/"falling" compares the current 60-period CCI to the previous bar's
# 60-period CCI (see determine_clock_mode). Everything else -> Choppy.
CCI_PINNED_BAND_MIN = -75
CCI_PINNED_BAND_MAX = 75

# SuperChoppy (Mode 2) = |CCI(60)| > CCI_SUPERCHOPPY_THRESHOLD -- an even more
# extreme reading than plain Choppy (Mode 1), checked BEFORE the Pinned band
# test in determine_clock_mode (see below). There's no overlap with the Pinned
# band (75 < 144) so check order doesn't matter for correctness today, but
# SuperChoppy is checked first anyway since it's the more specific condition.
CCI_SUPERCHOPPY_THRESHOLD = 144

CMF_PERIOD = 3

INDICATOR_5M_RANGE = '2d'   # 5-min bars, ~576 bars -- comfortable buffer over
                             # the 60-period CCI lookback; crypto trades 24/7
                             # so there's no session-gap to worry about.

# ClockMode/CMF are no longer frozen for the whole 15-min window -- they get
# re-pulled from Yahoo whenever a NEW 5m bar has actually closed, since that's
# the only point new information exists (re-fetching between closes just
# returns the same last bar). A 15-min window that opens on a :00/:05/:10/:15
# boundary spans exactly 3 bars, so there are 2 real refresh points after the
# window-open read: elapsed ~5min and ~10min.
#   REFRESH_ELAPSED_MARKS      -- elapsed seconds (from window open) at which
#                                  a new bar closes and a refresh becomes due.
#   REFRESH_LAG_BUFFER_SECONDS -- cushion added on top of each mark before
#                                  actually firing the refresh. Yahoo doesn't
#                                  publish a just-closed bar instantly, and
#                                  that publish lag isn't perfectly in sync
#                                  across tickers -- this buffer avoids
#                                  re-fetching right at the boundary and
#                                  pulling a stale/partial bar for whichever
#                                  ticker's feed happens to lag that cycle.
REFRESH_ELAPSED_MARKS = (5 * 60, 10 * 60)
REFRESH_LAG_BUFFER_SECONDS = 20


def _fetch_yahoo_chart(yahoo_ticker, rng, interval):
    url = f'https://query2.finance.yahoo.com/v8/finance/chart/{yahoo_ticker}'
    r = _yahoo_session.get(url, params={'range': rng, 'interval': interval}, timeout=15)
    r.raise_for_status()
    chart = r.json().get('chart', {})
    if chart.get('error'):
        raise RuntimeError(f"Yahoo error for {yahoo_ticker}: {chart['error']}")
    result = (chart.get('result') or [None])[0]
    if result is None:
        raise RuntimeError(f"No chart data returned for {yahoo_ticker!r}.")
    return result


def _last_n_complete_bars(result, n_needed):
    """Pulls H/L/C/V arrays out of a Yahoo chart 'result' payload, drops any
    bar with a None in H/L/C (a missing/None volume is treated as 0.0 rather
    than dropped -- CCI doesn't use volume at all, and a single zero-volume
    bar barely moves a 4-period CMF), and returns the most recent n_needed
    bars as a list of (high, low, close, volume) tuples, oldest-first. Raises
    if there aren't enough clean bars yet."""
    quotes = result['indicators']['quote'][0]
    highs = quotes.get('high', [])
    lows = quotes.get('low', [])
    closes = quotes.get('close', [])
    vols = quotes.get('volume', [])
    rows = []
    for h, l, c, v in zip(highs, lows, closes, vols):
        if h is None or l is None or c is None:
            continue
        rows.append((h, l, c, v if v is not None else 0.0))
    if len(rows) < n_needed:
        raise RuntimeError(f"Only {len(rows)} clean 5m bars available, need >= {n_needed}.")
    return rows[-n_needed:]


def fetch_5m_indicator_bars(yahoo_ticker, n_needed):
    result = _fetch_yahoo_chart(yahoo_ticker, rng=INDICATOR_5M_RANGE, interval='5m')
    return _last_n_complete_bars(result, n_needed)


def compute_cci(rows, period=CCI_PERIOD):
    """Standard Commodity Channel Index:
        TP_i     = (High_i + Low_i + Close_i) / 3
        SMA_TP   = mean(TP) over the period
        MeanDev  = mean(|TP_i - SMA_TP|) over the period
        CCI      = (TP_last - SMA_TP) / (0.015 * MeanDev)
    `rows` is oldest-first (high, low, close, volume) tuples; uses the last
    `period` of them and returns the CCI value as of the most recent bar."""
    window = rows[-period:]
    typical_prices = [(h + l + c) / 3 for h, l, c, v in window]
    sma_tp = sum(typical_prices) / period
    mean_dev = sum(abs(tp - sma_tp) for tp in typical_prices) / period
    if mean_dev == 0:
        return 0.0
    return (typical_prices[-1] - sma_tp) / (0.015 * mean_dev)


def compute_cmf(rows, period=CMF_PERIOD):
    """Chaikin Money Flow:
        MFM_i (Money Flow Multiplier) = ((Close_i - Low_i) - (High_i - Close_i)) / (High_i - Low_i)
        MFV_i (Money Flow Volume)     = MFM_i * Volume_i
        CMF = sum(MFV) over the period / sum(Volume) over the period
    A zero-range bar (High == Low) contributes an MFM of 0 rather than
    dividing by zero. `rows` is oldest-first (high, low, close, volume)."""
    window = rows[-period:]
    mfv_sum = 0.0
    vol_sum = 0.0
    for h, l, c, v in window:
        bar_range = h - l
        mfm = 0.0 if bar_range == 0 else ((c - l) - (h - c)) / bar_range
        mfv_sum += mfm * v
        vol_sum += v
    if vol_sum == 0:
        return 0.0
    return mfv_sum / vol_sum


def determine_clock_mode(asset_symbol):
    """Returns (mode, detail_dict). Pulls 5-min bars and computes 60-period
    CCI -- both its current value and the previous bar's value, to know if
    it's rising or falling -- for Pinned/Choppy classification (see
    CCI_PINNED_BAND_MIN/MAX above), plus 4-period Chaikin Money Flow for the
    directional bias (see cmf_bias()). Falls back to DEFAULT_CLOCK_MODE
    (detail=None) if data can't be fetched this cycle -- doesn't block
    trading on a flaky network call."""
    if MANUAL_CLOCK_MODE_OVERRIDE is not None:
        return MANUAL_CLOCK_MODE_OVERRIDE, None
    yahoo_ticker = ASSET_TO_YAHOO.get(asset_symbol)
    if not yahoo_ticker:
        return DEFAULT_CLOCK_MODE, None
    try:
        # +1 bar of buffer beyond the usual period+5 so cci_prev (the CCI as of
        # the bar before the most recent one) has its own full period to work with.
        rows = fetch_5m_indicator_bars(yahoo_ticker, n_needed=max(CCI_PERIOD, CMF_PERIOD) + 6)
        cci = compute_cci(rows)
        cci_prev = compute_cci(rows[:-1])   # same calc, one bar earlier -- for rising/falling
        cmf = compute_cmf(rows)
        live_price = rows[-1][2]  # most recent bar's close -- one Yahoo request covers both indicators + price

        rising = cci > cci_prev
        falling = cci < cci_prev
        pinned = ((CCI_PINNED_BAND_MIN <= cci <= CCI_PINNED_BAND_MAX and rising)
                  or (-CCI_PINNED_BAND_MAX <= cci <= -CCI_PINNED_BAND_MIN and falling))
        superchoppy = abs(cci) > CCI_SUPERCHOPPY_THRESHOLD
        mode = 2 if superchoppy else (0 if pinned else 1)

        detail = {
            'live_price': live_price,
            'cci': cci, 'cci_prev': cci_prev, 'cci_rising': rising,
            'cmf': cmf,
            'cci_period': CCI_PERIOD, 'cmf_period': CMF_PERIOD,
        }
        return mode, detail
    except Exception as e:
        log.warning(f"Clock mode auto-detect failed for {asset_symbol} ({yahoo_ticker}): {e}")
        return DEFAULT_CLOCK_MODE, None


def cmf_bias(mode_detail):
    """Directional bet-preference from the 4-period Chaikin Money Flow value
    already computed in mode_detail (see determine_clock_mode):
        CMF > 0.05  -> "up_only"   (positive money flow -- favor Up/yes entries)
        CMF < -0.05 -> "down_only" (negative money flow -- favor Down/no entries)
        -0.05 <= CMF <= 0.05 -> "flat" (no money-flow bias -- caller should treat
            this window as Choppy rather than Pinned; see cmf_flat_override at
            the call sites below)
        detail missing -> None (can't evaluate CMF at all this cycle; caller
            should NOT restrict on it, distinct from "flat")
    Applied only to Pinned windows at the call sites below (mirrors the old
    sr_proximity_bias's scope) -- move the final_mode_num==0 / mode_num==0
    checks there if CMF bias should also apply in Choppy windows too."""
    if not mode_detail:
        return None
    cmf = mode_detail.get('cmf', 0.0)
    if cmf > 0.15:
        return "up_only"
    elif cmf < -0.15:
        return "down_only"
    return "flat"


def format_mst_time(dt):
    """Formats a UTC-aware datetime in the trade-log's house style:
    'Day, MM/DD/YYYY, hh:mm:ss AM/PM MST' in Denver local time, no sub-second
    precision. Denver is on MDT (UTC-6) for most of the year, not MST (UTC-7) --
    the "MST" label is kept literal per James's convention elsewhere in this
    file (see write_session_report)."""
    denver = dt.astimezone(ZoneInfo("America/Denver"))
    return denver.strftime("%A, %m/%d/%Y, %I:%M:%S %p MST")


def new_trade_record(ticker, side, seg, entry_price_cents, contracts, stop_cents, mode_detail=None):
    """A single round-trip trade's essentials -- no per-poll time ticks, just the
    buy/stop/limit-sell facts and (once known) the exit outcome. Filled in further
    when the position closes (stop, limit-sell, or settlement).

    The CCI/CMF snapshot from window-open (see determine_clock_mode / cmf_bias) is
    logged under a self-documenting key:
        "[(CCI(60)p, CCI(60)c) || CMF(4)]": "[(cci_prev, cci_curr) || cmf]"
    None if mode_detail wasn't available that cycle (5m bar fetch failure fallback)."""
    side_label = "Up" if side == "yes" else "Down"
    signal_key = "[(CCI(60)p, CCI(60)c) || CMF(4)]"
    if mode_detail is not None:
        signal_val = f"[({mode_detail['cci_prev']:.2f}, {mode_detail['cci']:.2f}) || {mode_detail['cmf']:.4f}]"
    else:
        signal_val = None
    return {
        "asset": asset_symbol(ticker),
        "entry_time": format_mst_time(datetime.now(timezone.utc)),
        "segment": seg["label"],
        "side": side_label,
        signal_key: signal_val,
        "contracts": f"{contracts} contracts @ [stop = {stop_cents}c | ask = {entry_price_cents}c | limit_sell={seg['limit_sell']}c]",
        "cost_dollars": round(contracts * (entry_price_cents / 100.0), 4),
        "exit_time": None,
        "exit_reason": None,   # "stop" | "trend_stop" | "limit_sell" | "settlement_win" | "settlement_loss"
        "exit_price_cents": None,
        "proceeds_dollars": None,
        "pnl_dollars": None,
    }


def close_trade_record(record, exit_reason, exit_price_cents, proceeds_dollars):
    record["exit_time"] = format_mst_time(datetime.now(timezone.utc))
    record["exit_reason"] = exit_reason
    record["exit_price_cents"] = exit_price_cents
    record["proceeds_dollars"] = round(proceeds_dollars, 4)
    record["pnl_dollars"] = round(proceeds_dollars - record["cost_dollars"], 4)


def tally_trade_kinds(trade_log):
    """Counts trades by exit_reason ('stop', 'trend_stop', 'limit_sell',
    'settlement_win', 'settlement_loss', or 'still_open' if never closed),
    plus a breakdown by side (Up/Down) and by ClockMode segment (first5/
    middle5/last5). Lives near the top of the session report as a quick
    at-a-glance summary before wading into the full trades list."""
    by_exit_reason = {}
    by_side = {}
    by_segment = {}
    for t in trade_log:
        reason = t.get("exit_reason") or "still_open"
        by_exit_reason[reason] = by_exit_reason.get(reason, 0) + 1
        side = t.get("side", "unknown")
        by_side[side] = by_side.get(side, 0) + 1
        seg = t.get("segment", "unknown")
        by_segment[seg] = by_segment.get(seg, 0) + 1
    return {
        "total_trades": len(trade_log),
        "by_exit_reason": by_exit_reason,
        "by_side": by_side,
        "by_segment": by_segment,
    }


def write_session_report(session_start_time, session_start_balance, paper_balance, trade_log, rate_limit_hit_count=0):
    """Writes the session's trade log (no time-tick noise) to a timestamped JSON
    file for later plotting. Filename uses the moment the file is actually written
    (not session start), in Denver local time, e.g. CryptoClockBot07252026_0920PMMST.json.
    Note: Denver is on MDT (UTC-6) for most of the year, not MST (UTC-7) -- the "MST"
    suffix is kept literal here per request rather than switching to MDT in summer."""
    os.makedirs(REPORTS_DIR, exist_ok=True)
    session_end_time = datetime.now(timezone.utc)
    now_denver = session_end_time.astimezone(ZoneInfo("America/Denver"))
    stamp = now_denver.strftime("%m%d%Y_%I%M%p") + "mst"
    filename = f"CryptoClockBot{stamp}.json"
    path = os.path.join(REPORTS_DIR, filename)
    report = {
        "session_start": format_mst_time(session_start_time),
        "session_end": format_mst_time(session_end_time),
        "starting_balance": round(session_start_balance, 2),
        "ending_balance": round(paper_balance, 2),
        "net_pnl": round(paper_balance - session_start_balance, 2),
        "rate_limit_hits": rate_limit_hit_count,
        "trade_tally": tally_trade_kinds(trade_log),
        "segments_mode0_pinned": SEGMENTS_MODE0,
        "segments_mode1_choppy": SEGMENTS_MODE1,
        "segments_mode2_superchoppy": SEGMENTS_MODE2,
        "trades": trade_log,
    }
    try:
        with open(path, "w") as f:
            json.dump(report, f, indent=2)
        # Final shutdown message: full start-to-end span of the session in Denver
        # local time, e.g. "09:15 PM -> 09:47 PM MST (32 min)".
        start_denver = session_start_time.astimezone(ZoneInfo("America/Denver"))
        duration_mins = int((session_end_time - session_start_time).total_seconds() // 60)
        log.info(f"Session ran {start_denver.strftime('%I:%M %p')} -> {now_denver.strftime('%I:%M %p')} MST "
                 f"({duration_mins} min). Report written to {path} "
                 f"({len(trade_log)} trades, {rate_limit_hit_count} rate-limit hits)")
    except Exception as e:
        log.warning(f"Failed to write session report to {path}: {e}")
    return path


def compute_stop_cents(seg, entry_price_cents, dynamic_enabled):
    """Returns the stop-loss threshold (in cents) to lock in for a position entered
    at entry_price_cents within segment seg. Dynamic mode: average of the entry
    price and (buy_min - 1c). Static mode: just the segment's configured 'stop'."""
    if dynamic_enabled:
        alphaMin, betaEnt = 7, 2
        return round((alphaMin*(seg["buy_min"] - 2) + betaEnt*(entry_price_cents)) / ((alphaMin + betaEnt)))
    return seg["stop"]


class Position:
    def __init__(self, ticker, side, contracts, entry_price, stop_cents, limit_sell_cents, segment_label):
        self.ticker = ticker
        self.side = side  # "yes" (Up) or "no" (Down)
        self.contracts = contracts
        self.entry_price = entry_price
        self.opened_at = datetime.now(timezone.utc)
        # Locked in at entry from whichever TIME_SEGMENTS bucket was active then.
        self.stop_cents = stop_cents
        self.limit_sell_cents = limit_sell_cents
        self.segment_label = segment_label


def discover_crypto_series(client):
    """
    One-off helper: lists events across candidate series so you can
    confirm which prefix Kalshi actually uses for 15-min BTC/ETH
    up/down markets. Run this manually before trusting CANDIDATE_SERIES.
    """
    found = {}
    for prefix in CANDIDATE_SERIES:
        events = client.list_events(series_ticker=prefix, status="open")
        if events:
            found[prefix] = [e.get("event_ticker") for e in events]
    log.info(f"Series discovery result: {json.dumps(found, indent=2)}")
    return found


def find_active_15min_markets(client):
    """
    Pulls open markets across the configured crypto series and filters
    to ones expiring within the next 15 minutes (i.e. the live window).
    """
    candidates = []
    for prefix in CANDIDATE_SERIES:
        try:
            markets = client.list_markets(series_ticker=prefix, status="open")
        except Exception as e:
            log.warning(f"Series {prefix} not queryable: {type(e).__name__}: {e}")
            continue
        for m in markets:
            candidates.append(m)
    return candidates


def position_size(balance_dollars, price_cents, seg_label=None):
    """Contracts = balance_dollars ** ALLOCATION_EXPONENT[seg_label] dollars worth,
    converted to contract count (see ALLOCATION_EXPONENT above). seg_label=None (or
    a label missing from the table) falls back to DEFAULT_ALLOCATION_EXPONENT (0.5,
    i.e. the original unconditional sqrt(balance) behavior this replaced).
    An exponent of exactly 0.0 is special-cased to mean "no allocation" -> 0
    contracts, rather than balance**0 == 1 (which would mean "always spend $1")."""
    exponent = ALLOCATION_EXPONENT.get(seg_label, DEFAULT_ALLOCATION_EXPONENT)
    if exponent == 0:
        return 0
    dollars_to_spend = balance_dollars ** exponent
    price_dollars = price_cents / 100.0
    if price_dollars <= 0:
        return 0
    count = int(dollars_to_spend / price_dollars)
    return max(MIN_CONTRACTS, min(count, MAX_CONTRACTS))


def run():
    client = KalshiClient(API_KEY_ID, PRIVATE_KEY_PATH)
    open_positions = {}       # ticker -> Position (still active, being monitored)
    pending_settlement = {}   # ticker -> Position (market closed, result not yet confirmed)
    window_mode = {}          # ticker -> (mode_num, MODE_CONFIG[mode_num]) -- determined the first cycle
                               # a given 15-min market ticker is seen, then re-determined at each mid-window
                               # bar-close refresh (see REFRESH_ELAPSED_MARKS above). A position that's
                               # already open keeps its own locked-in stop/limit regardless of a mode change.
    window_sr_bias = {}       # ticker -> "up_only" / "down_only" / None -- optional CMF directional bias
                               # (see ENABLE_CMF_BIAS / cmf_bias()), set alongside window_mode, same refresh cadence.
    window_mode_detail = {}   # ticker -> mode_detail dict (cci/cci_prev/cmf snapshot) from the most recent
                               # ClockMode read (window-open or a later mid-window refresh) -- carried
                               # through to the trade log so each entry records the CCI/CMF reading that
                               # was live when that particular trade was opened.
    window_mode_refresh_idx = {}  # ticker -> index into REFRESH_ELAPSED_MARKS of the NEXT bar-close
                               # refresh still owed for this window (0, 1, or len(REFRESH_ELAPSED_MARKS)
                               # once all real refreshes for the window are used up). See
                               # REFRESH_ELAPSED_MARKS / REFRESH_LAG_BUFFER_SECONDS above.

    paper_balance = client.get_balance()   # starting reference point; tracked locally from here
    last_shown_balance = paper_balance     # baseline for the next printed summary
    session_start_balance = paper_balance  # baseline for the daily loss kill switch
    session_start_time = datetime.now(timezone.utc)
    trade_log = []  # list of new_trade_record() dicts, written out to JSON at session end
    mid_price_history = {}  # ticker -> deque of recent yes_mid samples, for the regression direction filter

    def _save_report_on_exit():
        # Fires on kill-switch shutdown, Ctrl+C, or a crash -- paper_balance and trade_log
        # are read fresh via closure at whatever their state is when the process actually exits.
        write_session_report(session_start_time, session_start_balance, paper_balance, trade_log,
                              rate_limit_hit_count=client.rate_limit_hit_count)
    atexit.register(_save_report_on_exit)

    # Pressing Enter in the console (easier than Ctrl+C on a phone keyboard) is a
    # two-stage confirm rather than an instant stop:
    #   1st press -> mutes routine logging for ENTER_QUIET_WINDOW_SECONDS (sells,
    #                trend stops, limit sells, and settlements still print).
    #   2nd press within that window -> confirms a real shutdown; manual_stop_requested
    #                gets set and the main loop breaks out gracefully (still triggers
    #                the atexit report save above).
    #   No 2nd press before the window elapses -> quiet window just lapses and normal
    #                logging resumes on its own (checked each cycle in the main loop).
    # Runs in a daemon thread so it never blocks shutdown on its own.
    manual_stop_requested = threading.Event()

    def _listen_for_enter():
        while True:
            try:
                input()
            except (EOFError, RuntimeError):
                return
            now = time.time()
            if _quiet_state["until"] is not None and now < _quiet_state["until"]:
                # Second press while still inside the quiet window -- confirmed stop.
                _quiet_state["until"] = None
                log.info("\n\nSecond Enter press -- confirming shutdown, saving report now: \n",
                         extra={"quiet_exempt": True})
                manual_stop_requested.set()
                return
            else:
                _quiet_state["until"] = now + ENTER_QUIET_WINDOW_SECONDS
                log.info(f"Enter pressed -- muting routine logging for {ENTER_QUIET_WINDOW_SECONDS}s "
                         f"(entries/stops/limit-sells/settlements still shown). Press Enter again within "
                         f"{ENTER_QUIET_WINDOW_SECONDS}s to end the session, or wait to resume normal logging.\n",
                         extra={"quiet_exempt": True})
    threading.Thread(target=_listen_for_enter, daemon=True).start()
    kill_switch_floor = session_start_balance * (1 - MAX_DAILY_LOSS_PCT / 100)
    # High-water mark for realized paper_balance (not equity/mark-to-market -- balance
    # only moves on actual game conclusions). Starts at session_start_balance; every
    # time balance sets a new ATH, kill_switch_floor gets recomputed off the new high
    # instead of staying pinned to the original session-start balance. This ratchets
    # the floor up as the balance grows, so a hot streak's realized gains are
    # progressively protected instead of the bot being willing to give back everything
    # down to the original MAX_DAILY_LOSS_PCT off the session open.
    session_high_water_mark = session_start_balance
    # Soft pause: reversible. Blocks new entries while equity <= floor, but existing
    # positions keep being tracked/exited normally via their own stop/limit checks.
    # If equity recovers above the floor before everything currently open/pending has
    # resolved, entries resume automatically -- no restart needed.
    kill_switch_soft_paused = False
    # Hard stop: irreversible. Only set once we're still paused AND every position from
    # the current batch (open_positions + pending_settlement) has fully resolved on its
    # own -- i.e. the "current game" has concluded -- and equity is still under the floor
    # at that point. That's the "official" kill decision.
    kill_switch_hard_stopped = False
    asset_stats = {asset_symbol(s): {"in": 0.0, "out": 0.0} for s in CANDIDATE_SERIES}
    was_waiting = False
    open_positions_mtm_value = 0.0  # mark-to-market value of open positions; recomputed each
    # loop pass. Initialized here (not just inside the loop) so print_summary's closure has
    # a value to read even on the very first call, before the first mtm pass has run.

    def record_flow(ticker, in_amt=0.0, out_amt=0.0):
        """Silently books the cash flow -- no print here."""
        nonlocal paper_balance
        asset = asset_symbol(ticker)
        stats = asset_stats.setdefault(asset, {"in": 0.0, "out": 0.0})
        stats["in"] += in_amt
        stats["out"] += out_amt
        paper_balance += in_amt + out_amt

    def print_summary(quiet_exempt=False):
        """Prints the balance/P&L line using whatever has accumulated since the last print.
        quiet_exempt=True keeps it visible during an Enter-triggered quiet window -- used
        when this follows a sell/exit event (stop, trend stop, limit sell, settlement)."""
        nonlocal last_shown_balance
        prev_balance = last_shown_balance
        asset_lines = [
            f"{a} (in {format_money(s['in'])}: out {format_money(s['out'])}: net {format_money(s['in']+s['out'])})"
            for a, s in asset_stats.items()
        ]
        parts = "\n| ".join(asset_lines)
        net_total = paper_balance - prev_balance
        current_equity = paper_balance + open_positions_mtm_value
        msg = (f"\n[ {parts} ]\n"
               f"| Prev Bal: ${prev_balance:.2f} || NET: {format_money(net_total)} ||\n"
               f"|  New Bal: ${paper_balance:.2f} || Current Equity ≈ ${current_equity:.2f} ||\n")
        if client.rate_limit_hit_count:
            msg += f"\nRate-limit hits this session: {client.rate_limit_hit_count}"
        log.info(msg, extra={"quiet_exempt": quiet_exempt})
        last_shown_balance = paper_balance

    mode_note = ("MANUAL override -> always Mode " + str(MANUAL_CLOCK_MODE_OVERRIDE)
                 if MANUAL_CLOCK_MODE_OVERRIDE is not None else "AUTO (daily pivot S1/R1 per crypto)")
    startup_lines = [f"\n\nStarting bot...DRY_RUN={DRY_RUN}. MaxSpread={MAX_ENTRY_SPREAD_CENTS}c. ClockMode: {mode_note}. \n\n\nTime-phased scales:", ""]
    for mode_num, cfg in MODE_CONFIG.items():
        startup_lines.append("")
        startup_lines.append(f"\n -- Mode {mode_num} ({cfg['label']}): regression_buy={cfg['regression_buy']} "
                              f"regression_sell={cfg['regression_sell']} dynamic_stop={cfg['dynamic_stop']}")
        for seg in cfg["segments"]:
            if cfg["dynamic_stop"]:
                example_stop = compute_stop_cents(seg, (seg["buy_min"] + seg["buy_max"]) // 2, True)
                stop_str = f"stop=avg(entry, {seg['buy_min']-1}c) [e.g. ~{example_stop}c at mid-range entry]"
            else:
                stop_str = f"stop {seg['stop']}c"
            startup_lines.append(f"    [{seg['label']}] {seg['elapsed_min']//60}-{seg['elapsed_max']//60}min: "
                                  f"buy {seg['buy_min']}-{seg['buy_max']}c, {stop_str}, limit_sell {seg['limit_sell']}c")
    startup_lines.append("")
    startup_lines.append(f"\nStarting paper balance: ${paper_balance:.2f} | Kill switch floor ({MAX_DAILY_LOSS_PCT}% max loss): ${kill_switch_floor:.2f}\n\n\n")
    log.info("\n".join(startup_lines))

    # Counts consecutive "quiet" ticks (nothing happened -- no entry/exit/settlement/
    # mode change/etc.) so the heartbeat line can be throttled to once every
    # HEARTBEAT_EVERY_N_TICKS instead of printing on every single poll cycle.
    quiet_tick_count = 0

    def show_heartbeat():
        """Call on a cycle where nothing else was logged. Only actually prints a
        line (and the blank spacer after it) every HEARTBEAT_EVERY_N_TICKS calls;
        returns True if it printed, False if it stayed silent."""
        nonlocal quiet_tick_count
        quiet_tick_count += 1
        if quiet_tick_count % HEARTBEAT_EVERY_N_TICKS == 0:
            log.info("", extra={"tick": True})
            return True
        return False

    while True:
        if _quiet_state["until"] is not None and time.time() >= _quiet_state["until"]:
            _quiet_state["until"] = None
            log.info(f"{ENTER_QUIET_WINDOW_SECONDS}s quiet window elapsed with no second Enter press -- "
                     f"\nresuming normal logging.", extra={"quiet_exempt": True})
        try:
            markets = find_active_15min_markets(client)
            by_ticker = {m["ticker"]: m for m in markets}

            # --- Resolve any pending settlements first ---
            for ticker in list(pending_settlement.keys()):
                try:
                    fresh = client.get_market(ticker)
                except Exception as e:
                    log.warning(f"Could not fetch settlement result for {display_ticker(ticker)}: {e}")
                    continue
                result = fresh.get("result")
                if result not in ("yes", "no"):
                    continue  # not settled yet, check again next cycle
                pos = pending_settlement.pop(ticker)
                won = (result == pos.side)
                proceeds = pos.contracts * 1.00 if won else 0.0
                outcome = "WON" if won else "LOST"
                log.info(f"{display_ticker(ticker)} settled {result.upper()} -> position {outcome}", extra={"quiet_exempt": True})
                close_trade_record(pos.trade_record, "settlement_win" if won else "settlement_loss", 100 if won else 0, proceeds)
                record_flow(ticker, out_amt=proceeds)
                print_summary(quiet_exempt=True)

            if not markets:
                log.warning("No active 15-min crypto markets found this cycle.")

            # --- Consensus pre-pass: determine (or re-determine) each due ticker's raw
            # ClockMode FIRST, before any trading logic runs, then apply a cross-asset
            # override: if 2 or more assets read Choppy this cycle, force ALL of them
            # (including any that individually read Pinned) to Choppy too. Crypto assets
            # are highly correlated, so when multiple simultaneously go Choppy it's more
            # likely a market-wide regime shift than one asset sitting alone as noise on
            # its own S1/R1 boundary -- a lone Pinned outlier in that situation is more
            # likely the noisy read than the other N-1 agreeing Choppy assets are.
            #
            # A ticker is "due" here for one of two reasons:
            #   - brand new (first fresh cycle for this window) -> initial read
            #   - already has a window open, but elapsed has crossed its next
            #     REFRESH_ELAPSED_MARKS boundary (+ REFRESH_LAG_BUFFER_SECONDS) -> a new
            #     5m bar has closed on Yahoo's side, so it's worth re-pulling. See
            #     REFRESH_ELAPSED_MARKS above for why there are only 2 of these per window.
            pending_new_modes = {}  # ticker -> (raw_mode_num, mode_detail, is_refresh)
            for m in markets:
                ticker = m["ticker"]
                status = m.get("status")
                secs_left = seconds_remaining(m)
                is_fresh = secs_left is not None and secs_left > 5
                if status != "active" or not is_fresh:
                    continue
                elapsed_for_refresh = elapsed_seconds(secs_left)
                if ticker not in window_mode:
                    pending_new_modes[ticker] = (*determine_clock_mode(asset_symbol(ticker)), False)
                    continue
                refresh_idx = window_mode_refresh_idx.get(ticker, len(REFRESH_ELAPSED_MARKS))
                if (refresh_idx < len(REFRESH_ELAPSED_MARKS)
                        and elapsed_for_refresh is not None
                        and elapsed_for_refresh >= REFRESH_ELAPSED_MARKS[refresh_idx] + REFRESH_LAG_BUFFER_SECONDS):
                    pending_new_modes[ticker] = (*determine_clock_mode(asset_symbol(ticker)), True)

            choppy_count = sum(1 for mode_num, _, _ in pending_new_modes.values() if mode_num == 1)
            consensus_forced = choppy_count >= 7
            for ticker, (raw_mode_num, mode_detail, is_refresh) in pending_new_modes.items():
                if is_refresh and mode_detail is None:
                    # Refresh fetch failed this cycle -- don't clobber a good existing
                    # reading with a DEFAULT_CLOCK_MODE fallback; just retry next cycle
                    # (refresh_idx isn't advanced, so it stays "due").
                    log.warning(f"{display_ticker(ticker)} mid-window ClockMode refresh failed this cycle -- "
                                f"keeping previous reading, will retry.")
                    continue
                # Consensus only pushes a Pinned (0) read up to Choppy (1) -- a raw
                # SuperChoppy (2) read is a MORE extreme condition than Choppy, so it
                # must not get overwritten/downgraded back to 1 here.
                final_mode_num = 1 if (consensus_forced and raw_mode_num == 0) else raw_mode_num
                # CMF bias only evaluated for windows that would otherwise be Pinned (Mode 0).
                sr_bias = (cmf_bias(mode_detail)
                           if (ENABLE_CMF_BIAS and final_mode_num == 0) else None)
                # "flat" means CMF shows no money-flow edge -- rather than blocking entries
                # outright, treat the window as Choppy until the next refresh so it falls
                # back to Choppy's regression-only entry gating (no CMF side-filter applied).
                cmf_flat_override = sr_bias == "flat"
                if cmf_flat_override:
                    final_mode_num = 1
                    sr_bias = None
                mode_cfg = MODE_CONFIG[final_mode_num]
                window_mode[ticker] = (final_mode_num, mode_cfg)
                window_sr_bias[ticker] = sr_bias
                window_mode_detail[ticker] = mode_detail
                if is_refresh:
                    window_mode_refresh_idx[ticker] = window_mode_refresh_idx.get(ticker, 0) + 1
                else:
                    window_mode_refresh_idx[ticker] = 0
                forced_note = (f" \n[CONSENSUS OVERRIDE: {choppy_count}/{len(pending_new_modes)} assets Choppy this cycle -- forcing Choppy]"
                               if consensus_forced and raw_mode_num == 0 else "")
                if cmf_flat_override:
                    forced_note += " \n[CMF FLAT -- treating window as Choppy]"
                refresh_note = ""
                if is_refresh:
                    refresh_note = f" [MID-WINDOW REFRESH #{window_mode_refresh_idx[ticker]}]"
                if mode_detail is not None:
                    cci_p = mode_detail['cci_period']
                    cmf_p = mode_detail['cmf_period']
                    snapshot_note = (f"[(CCI({cci_p})p, CCI({cci_p})c) | CMF({cmf_p}) | cmfbias] : \n"
                                     f"[({mode_detail['cci_prev']:.2f}, {mode_detail['cci']:.2f}) | "
                                     f"{mode_detail['cmf']:.4f} | {sr_bias or 'none'}]")
                    log.info(f"{display_ticker(ticker)}  price={mode_detail['live_price']:.4f} \nClockMode -> {final_mode_num} ({mode_cfg['label']}){refresh_note}{forced_note}: "
                             f"\n{snapshot_note}\n\n")
                else:
                    log.info(f"{display_ticker(ticker)} \nClockMode -> {final_mode_num} ({mode_cfg['label']}){refresh_note}{forced_note} "
                             f"[fallback -- 5m bar fetch unavailable this cycle]")

            heartbeat_lines = []
            fresh_count = 0
            open_positions_mtm_value = 0.0  # sum of open positions' value at current bid, for equity calc

            for m in markets:
                ticker = m["ticker"]
                yes_ask = to_cents(m.get("yes_ask_dollars"))
                yes_bid = to_cents(m.get("yes_bid_dollars"))
                no_ask = to_cents(m.get("no_ask_dollars"))
                no_bid = to_cents(m.get("no_bid_dollars"))
                status = m.get("status")
                secs_left = seconds_remaining(m)
                is_fresh = secs_left is not None and secs_left > 5

                if status != "active" or not is_fresh:
                    if ticker in open_positions:
                        log.info(f"{display_ticker(ticker)} closed. Awaiting settlement result...", extra={"quiet_exempt": True})
                        pending_settlement[ticker] = open_positions.pop(ticker)
                    window_mode.pop(ticker, None)
                    window_mode_detail.pop(ticker, None)
                    window_mode_refresh_idx.pop(ticker, None)
                    continue

                fresh_count += 1
                mins_left_str = f"{secs_left/60:.1f}m"
                heartbeat_lines.append(
                    f"{display_ticker(ticker)} | {mins_left_str} left | Up bid/ask: {yes_bid}/{yes_ask} | Down bid/ask: {no_bid}/{no_ask}"
                )

                # ClockMode for this window was already determined (and consensus-adjusted)
                # in the pre-pass above. Defensive fallback only -- shouldn't normally hit,
                # since the pre-pass covers every ticker that's active+fresh+not-yet-locked.
                if ticker not in window_mode:
                    mode_num, mode_detail = determine_clock_mode(asset_symbol(ticker))
                    sr_bias = (cmf_bias(mode_detail)
                               if (ENABLE_CMF_BIAS and mode_num == 0) else None)
                    if sr_bias == "flat":
                        # Same flat-CMF -> treat-as-Choppy fallback as the main pre-pass above.
                        mode_num = 1
                        sr_bias = None
                    window_mode[ticker] = (mode_num, MODE_CONFIG[mode_num])
                    window_sr_bias[ticker] = sr_bias
                    window_mode_detail[ticker] = mode_detail
                    window_mode_refresh_idx[ticker] = 0
                    log.warning(f"{display_ticker(ticker)} ClockMode missed the consensus pre-pass -- determined individually as fallback.")
                mode_num, mode_cfg = window_mode[ticker]

                # Feed the regression direction filter every cycle (even while holding a
                # position), so history keeps accumulating rather than gapping while a trade is open.
                # elapsed_now is computed once here (same elapsed clock current_segment uses
                # further below) and drives which third's REGRESSION_PERIODS set applies.
                elapsed_now = elapsed_seconds(secs_left)
                _yes_mid_now = (yes_bid + yes_ask) / 2 if yes_bid is not None and yes_ask is not None else None
                if _yes_mid_now is not None:
                    mid_price_history.setdefault(ticker, deque(maxlen=REGRESSION_HISTORY_LEN)).append(_yes_mid_now)
                _active_reg_periods = regression_periods_for_elapsed(elapsed_now)
                _avg_slope = (regression_avg_slope(mid_price_history.get(ticker, ()), _active_reg_periods)
                              if (mode_cfg["regression_buy"] or mode_cfg["regression_sell"]) else None)
                # seg (first5/middle5/last5) is computed here -- earlier than it used to be --
                # because it now also drives the time-phased SELL flat-zone threshold below,
                # not just the entry buy-range check further down.
                seg = current_segment(secs_left, mode_cfg["segments"])
                # Same underlying slope, classified against TWO independently time-phased
                # flat-zone thresholds, both keyed off the SAME seg (first5/middle5/last5,
                # from SEGMENTS_MODE0/1): reg_dir_buy (entry gating) via
                # regression_flat_buy_for_segment, reg_dir_sell (trend-stop exit) via
                # regression_flat_sell_for_segment. Tune the two tables independently --
                # they share the boundaries but not the values.
                reg_dir_buy = classify_slope_direction(_avg_slope, regression_flat_buy_for_segment(seg))
                reg_dir_sell = classify_slope_direction(_avg_slope, regression_flat_sell_for_segment(seg))
                # reg_dir_* is read off yes_mid: 'up' means mid is trending up, 'down' means
                # trending down, 'flat'/None means no clear signal (not enough history, or
                # slope inside the dead zone). reg_dir_buy gates new entries (if this mode's
                # regression_buy is on); reg_dir_sell drives the early trend-reversal stop on
                # positions already held (if this mode's regression_sell is on).

                # --- Manage existing position: stop-loss, trend-reversal stop, AND limit-sell check ---
                # stop_cents/limit_sell_cents thresholds are whatever was locked in at entry
                # time -- they do NOT change if the window has since rolled into a later
                # TIME_SEGMENTS bucket. The trend-reversal stop is separate: it fires the
                # moment the regression flips against the position, regardless of price level,
                # so it can exit before price has actually fallen all the way to stop_cents.
                if ticker in open_positions:
                    pos = open_positions[ticker]
                    current_bid = yes_bid if pos.side == "yes" else no_bid
                    current_ask = yes_ask if pos.side == "yes" else no_ask
                    current_bid = current_bid or 0
                    current_ask = current_ask or 0
                    current_mid = (current_bid + current_ask) / 2
                    side_label = "Up" if pos.side == "yes" else "Down"
                    trend_reversed = mode_cfg["regression_sell"] and (
                        (pos.side == "yes" and reg_dir_sell == "down") or
                        (pos.side == "no" and reg_dir_sell == "up")
                    )

                    if current_mid < pos.stop_cents:
                        log.info(f"({side_label}, {pos.segment_label} entry): "
                                 f"mid={current_mid:.1f}c < stop {pos.stop_cents}c",
                                 extra={"quiet_exempt": True, "lead_text": f"\n\nStop triggered on {display_ticker(ticker)}"})
                        client.place_market_order(ticker, "sell", pos.side, pos.contracts, current_bid)
                        proceeds = pos.contracts * (current_bid / 100.0)  # actual sellable price
                        close_trade_record(pos.trade_record, "stop", current_bid, proceeds)
                        record_flow(ticker, out_amt=proceeds)
                        print_summary(quiet_exempt=True)
                        open_positions.pop(ticker, None)
                    elif trend_reversed:
                        log.info(f"({side_label}, {pos.segment_label} entry): "
                                 f"regression flipped to '{reg_dir_sell}' against the position (mid={current_mid:.1f}c)",
                                 extra={"quiet_exempt": True, "lead_text": f"\n\nTrend Stop triggered on {display_ticker(ticker)}"})
                        client.place_market_order(ticker, "sell", pos.side, pos.contracts, current_bid)
                        proceeds = pos.contracts * (current_bid / 100.0)
                        close_trade_record(pos.trade_record, "trend_stop", current_bid, proceeds)
                        record_flow(ticker, out_amt=proceeds)
                        print_summary(quiet_exempt=True)
                        open_positions.pop(ticker, None)
                    elif current_bid >= pos.limit_sell_cents:
                        log.info(f"({side_label}, {pos.segment_label} entry): "
                                 f"bid={current_bid}c >= limit {pos.limit_sell_cents}c",
                                 extra={"quiet_exempt": True, "lead_text": f"\n\nLimit Sell (take-profit) triggered on {display_ticker(ticker)}"})
                        client.place_market_order(ticker, "sell", pos.side, pos.contracts, current_bid)
                        proceeds = pos.contracts * (current_bid / 100.0)
                        close_trade_record(pos.trade_record, "limit_sell", current_bid, proceeds)
                        record_flow(ticker, out_amt=proceeds)
                        print_summary(quiet_exempt=True)
                        open_positions.pop(ticker, None)
                    else:
                        # Still open -- mark it to market at current bid (what it'd fetch if sold now)
                        # so the kill-switch equity check reflects real drawdown, not just cash-in-flight.
                        open_positions_mtm_value += pos.contracts * (current_bid / 100.0)
                    continue  # already in a position on this market, skip entry check

                # --- Entry check: which time segment are we in (for THIS window's ClockMode), and
                # is price in that segment's buy range? seg was already computed earlier this
                # cycle (feeds the time-phased sell threshold too), so just reuse it here. ---

                yes_mid = (yes_bid + yes_ask) / 2 if yes_bid is not None and yes_ask is not None else None
                no_mid = (no_bid + no_ask) / 2 if no_bid is not None and no_ask is not None else None

                # reg_dir_buy was already computed earlier this cycle (right after feeding history).
                # 'up' favors a yes/Up buy, 'down' favors a no/Down buy, 'flat'/None -> skip entry.
                # Gated by this window's regression_buy flag (Mode 1/Choppy still uses regression
                # to pick entry direction even though it skips regression on the sell side).
                yes_ok_reg = (not mode_cfg["regression_buy"]) or (reg_dir_buy == "up")
                no_ok_reg = (not mode_cfg["regression_buy"]) or (reg_dir_buy == "down")

                # Optional CMF directional bias (ENABLE_CMF_BIAS), Pinned windows only,
                # locked in at window-open (see window_sr_bias / cmf_bias). Additional filter
                # on top of the regression gate above, not a replacement -- a side still has to
                # pass reg_dir_buy too.
                #   "down_only" -> vetoes yes entries
                #   "up_only"   -> vetoes no entries
                #   None        -> no restriction. Covers: Choppy window, ENABLE_CMF_BIAS off,
                #                  mode_detail missing that cycle, OR a flat CMF reading -- flat
                #                  windows get bumped to Choppy mode entirely at window-open (see
                #                  cmf_flat_override above) rather than being filtered here.
                sr_bias = window_sr_bias.get(ticker)
                if sr_bias == "down_only":
                    yes_ok_reg = False
                elif sr_bias == "up_only":
                    no_ok_reg = False

                triggered_side = None
                triggered_ask = None  # actual ask used for cost/sizing, not the mid used to trigger
                if seg is not None and not kill_switch_soft_paused:
                    if (yes_mid is not None and seg["buy_min"] <= yes_mid <= seg["buy_max"]
                            and yes_bid is not None and yes_ask is not None
                            and (yes_ask - yes_bid) <= MAX_ENTRY_SPREAD_CENTS
                            and yes_ok_reg):
                        triggered_side, triggered_ask = "yes", yes_ask
                    elif (no_mid is not None and seg["buy_min"] <= no_mid <= seg["buy_max"]
                            and no_bid is not None and no_ask is not None
                            and (no_ask - no_bid) <= MAX_ENTRY_SPREAD_CENTS
                            and no_ok_reg):
                        triggered_side, triggered_ask = "no", no_ask

                if triggered_side:
                    count = position_size(paper_balance, triggered_ask, seg["label"])
                    if count < MIN_CONTRACTS:
                        log.info(f"Skipping {display_ticker(ticker)}: balance too low for min position size")
                        continue
                    label = "UP" if triggered_side == "yes" else "DOWN"
                    stop_cents_for_pos = compute_stop_cents(seg, triggered_ask, mode_cfg["dynamic_stop"])
                    entry_mid = yes_mid if triggered_side == "yes" else no_mid
                    est_cost = count * (triggered_ask + 3) / 100
                    log.info(f"[Mode {mode_num}/{mode_cfg['label']}, {seg['label']}]: "
                             f"buying {count} contracts @ [stop = {stop_cents_for_pos}c | "
                             f"ask = {triggered_ask}c | limit_sell={seg['limit_sell']}c] ≈ ${est_cost:.2f}",
                             extra={"quiet_exempt": True,
                                    "lead_text": f"\n\n{label} Entry triggered on {display_ticker(ticker)}"})
                    client.place_market_order(ticker, "buy", triggered_side, count, triggered_ask)
                    open_positions[ticker] = Position(
                        ticker, triggered_side, count, triggered_ask,
                        stop_cents=stop_cents_for_pos, limit_sell_cents=seg["limit_sell"], segment_label=seg["label"],
                    )
                    record = new_trade_record(ticker, triggered_side, seg, triggered_ask, count, stop_cents_for_pos,
                                               mode_detail=window_mode_detail.get(ticker))
                    trade_log.append(record)
                    open_positions[ticker].trade_record = record
                    cost = count * (triggered_ask / 100.0)
                    record_flow(ticker, in_amt=-cost)

            # On cycles where nothing else got logged (no entry/stop/settlement),
            # emit a blank-message log line marked as a tick, so it shows just the
            # time (no date, no double timestamp).
            if fresh_count == len(CANDIDATE_SERIES):
                showed_heartbeat = show_heartbeat()
                was_waiting = False
            else:
                if not was_waiting:
                    print_summary()
                    was_waiting = True
                    quiet_tick_count = 0  # a real state change -- restart the quiet window
                    showed_heartbeat = True
                else:
                    showed_heartbeat = show_heartbeat()

        except Exception as e:
            log.error(f"Cycle error: {e}", exc_info=True)
            showed_heartbeat = True  # errors always show, so keep the spacer too

        # Equity = cash + mark-to-market value of anything still open right now. Using
        # equity instead of raw cash means capital that's simply deployed in an
        # unresolved position isn't mistaken for a loss.
        equity = paper_balance + open_positions_mtm_value

        # ATH check uses realized paper_balance (not equity/mark-to-market) -- balance
        # only moves when a game actually concludes (stop/limit/settlement), so this
        # ratchets the floor on realized results rather than on open positions that
        # could still swing back before they resolve.
        if paper_balance > session_high_water_mark:
            old_floor = kill_switch_floor
            session_high_water_mark = paper_balance
            kill_switch_floor = session_high_water_mark * (1 - MAX_DAILY_LOSS_PCT / 100)
            log.info(f"New balance ATH ${paper_balance:.2f} -- kill switch floor recomputed: "
                     f"${old_floor:.2f} -> ${kill_switch_floor:.2f}")

        if equity <= kill_switch_floor:
            if not kill_switch_soft_paused:
                kill_switch_soft_paused = True
                log.info(f"!!! SOFT PAUSE: equity ${equity:.2f} (cash ${paper_balance:.2f} + "
                         f"open positions ${open_positions_mtm_value:.2f}) <= floor ${kill_switch_floor:.2f} "
                         f"({MAX_DAILY_LOSS_PCT}% max loss). No new entries -- existing positions still tracked "
                         f"and exited normally. Will resume automatically if equity recovers, or make an official "
                         f"call once the current game's positions finish resolving.")
        elif kill_switch_soft_paused:
            kill_switch_soft_paused = False
            log.info(f"Equity recovered to ${equity:.2f} > floor ${kill_switch_floor:.2f} -- resuming new entries.")

        # "Current game concluded" = everything that was open/pending has resolved on its
        # own (via stop/limit/settlement), with no new entries having been allowed in the
        # meantime because we're still paused. That's the moment to make the official call.
        if kill_switch_soft_paused and not open_positions and not pending_settlement:
            if equity <= kill_switch_floor:
                kill_switch_hard_stopped = True
                log.info(f"!!! OFFICIAL KILL: current game concluded with equity ${equity:.2f} still <= "
                         f"floor ${kill_switch_floor:.2f}. Shutting down.")
            else:
                kill_switch_soft_paused = False
                log.info(f"Current game concluded with equity ${equity:.2f} back above floor -- resuming entries.")

        if manual_stop_requested.is_set():
            # Confirmation message already logged by the listener thread on the 2nd Enter press.
            break

        if kill_switch_hard_stopped:
            break

        if _quiet_state["until"] is None and showed_heartbeat:
            print("", flush=True)
        time.sleep(POLL_SECONDS)


if __name__ == "__main__":
    # First run: uncomment the next two lines to confirm your series tickers
    #client = KalshiClient(API_KEY_ID, PRIVATE_KEY_PATH)
    #discover_crypto_series(client)

    run()
