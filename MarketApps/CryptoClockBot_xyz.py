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

API_KEY_ID = "YOUROWNAPIKEY"
PRIVATE_KEY_PATH = os.path.join(os.getcwd(), '++MarketApps/reports/IMPORTANTKEYPATH.txt')
BASE_URL = "https://api.elections.kalshi.com"

REPORTS_DIR = os.path.join(os.getcwd(), '++MarketApps', 'reports')  # session trade-log JSON output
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

#FULL_CANDIDATE_SERIES = ["KXBTC15M", "KXETH15M", "KXSOL15M", "KXXRP15M", "KXHYPE15M", "KXDOGE15M", "KXBNB15M", "KXZEC15M"]
CANDIDATE_SERIES = ["KXBTC15M", "KXETH15M", "KXSOL15M", "KXHYPE15M", "KXBNB15M", "KXZEC15M"]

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
# whether the live price is pinned inside the daily pivot's S1/R1 band (Mode 0)
# or has broken outside it (Mode 1). MANUAL_CLOCK_MODE_OVERRIDE lets you force
# a fixed mode for all windows (0, 1) or leave it None for full automation.
MANUAL_CLOCK_MODE_OVERRIDE = None   # None = auto | 0 = force Pinned | 1 = force Choppy
DEFAULT_CLOCK_MODE = 1  # fallback mode if the pivot/live-price fetch fails for a cycle

# Optional: S/R proximity bias, Pinned (Mode 0) windows only. When enabled, splits
# that window's effective_support..effective_resistance band (same band ClockMode
# itself uses -- see determine_clock_mode) into three equal thirds and, based on
# where the live crypto price sits within it at window-open, additionally restricts
# which side is allowed to enter for that window's whole lifetime:
#   upper third (near resistance) -> Down entries only (price looks stretched high,
#                                     favor mean-reversion back down)
#   lower third (near support)    -> Up entries only   (price looks stretched low,
#                                     favor mean-reversion back up)
#   middle third                  -> no additional restriction, existing regression
#                                     gating alone decides direction as before
# This is a FILTER on top of the existing regression entry gate, not a replacement --
# a side still also has to pass reg_dir_buy to trigger. Computed ONCE at window-open
# (same call, same live_price snapshot as ClockMode itself) and held fixed for that
# window, mirroring how ClockMode/stop/limit are all locked in per-window rather than
# re-evaluated every poll cycle. No effect on Choppy (Mode 1) windows.
ENABLE_SR_PROXIMITY_BIAS = True

SEGMENTS_MODE0 = [  # Pinned / Stable -- price boxed inside yesterday's S1..R1 band
    {"label": "first5",
    "elapsed_min": 0,
    "elapsed_max": 6 * 60,
    "buy_min": 25,
    "buy_max": 38,
    "stop": 18, # static stop
    "limit_sell": 53,},
    {"label": "middle5",
    "elapsed_min": 6 * 60,
    "elapsed_max": 11 * 60,
    "buy_min": 32,
    "buy_max": 45,
    "stop": 27, #static stop
    "limit_sell": 59,},
    {"label": "last5",
    "elapsed_min": 11 * 60,
    "elapsed_max": 15 * 60,
    "buy_min": 45,
    "buy_max": 56,
    "stop": 38, #static stop
    "limit_sell": 67,},]

SEGMENTS_MODE1 = [  # On The Move / Choppy -- price has broken outside S1..R1
    {"label": "first5",
    "elapsed_min": 0,
    "elapsed_max": 0,
    "buy_min": 0,
    "buy_max": 0,
    "stop": 0, # static stop
    "limit_sell": 0,},
    {"label": "middle5",
    "elapsed_min": 0,
    "elapsed_max": 0,
    "buy_min": 0,
    "buy_max": 0,
    "stop": 0, #static stop
    "limit_sell": 0,},
    {"label": "last5",
    "elapsed_min": 11 * 60,
    "elapsed_max": 15 * 60,
    "buy_min": 75,
    "buy_max": 88,
    "stop": 59, #static stop
    "limit_sell": 99,},]

# Per-mode behavior flags:
#  - regression_buy:  gate new entries on the multi-period regression direction filter
#  - regression_sell: let a regression flip trigger an early TREND STOP exit on an
#                      open position (independent of buy gating -- Mode 1 uses
#                      regression to pick entries but NOT to bail out of them)
#  - dynamic_stop:    compute_stop_cents averages entry price w/ buy_min-1 instead
#                      of using the segment's fixed 'stop'
MODE_CONFIG = {
    0: {"label": "Pinned",  "segments": SEGMENTS_MODE0, "regression_buy": True,  "regression_sell": True,  "dynamic_stop": True},
    1: {"label": "Choppy",  "segments": SEGMENTS_MODE1, "regression_buy": True, "regression_sell": True, "dynamic_stop": False},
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
First_REGRESSION_PERIODS = (5, 8, 13, 21, 34)   # elapsed 0-5min
Second_REGRESSION_PERIODS = (3, 5, 8, 13, 21)          # elapsed 5-10min
Third_REGRESSION_PERIODS = (2, 3, 5, 8, 13)                   # elapsed 10-15min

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
    "first5":  0.40,   # 0-6min (Mode0) / (Mode1 gap) -- matches old single static value
    "middle5": 0.30,   # 6-11min (Mode0) / 0min (Mode1 gap) -- tune independently as needed
    "last5":   0.20,   # 11-15min (both modes) -- tune independently as needed
}
DEFAULT_REGRESSION_FLAT_BUY = REGRESSION_FLAT_BUY_CENTS_PER_SAMPLE["middle5"]  # fallback when seg is None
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
    "first5":  0.60,   # 0-6min (Mode0) / (Mode1 gap) -- more patient
    "middle5": 0.40,   # 6-11min (Mode0) / 0min (Mode1 gap) -- 
    "last5":   0.30,   # 11-15min (both modes) -- quicker to bail near settlement
}
DEFAULT_REGRESSION_FLAT_SELL = REGRESSION_FLAT_SELL_CENTS_PER_SAMPLE["middle5"]  # fallback when seg is None
# classify_slope_direction relies on the sign: it compares avg_slope > threshold for "up"
# and avg_slope < -threshold for "down". A negative threshold here silently breaks that
# symmetry and biases the classifier toward "up" almost unconditionally -- do not flip this sign.

# --- Clock mode auto-switch: daily pivot / R1 / S1 per crypto ---
# Same cache directory PortfolioViewer0365 uses for its Yahoo data, so both
# tools share one place on disk. Pivot files are namespaced with a "_pivot"
# suffix so they never collide with PortfolioViewer's own period-keyed cache.
PIVOT_CACHE_DIR = os.path.join(os.getcwd(), '++MarketApps', 'stock_cache')
# Bump this any time the pivot/SD-band CALCULATION changes (source data, bucketing
# rules, formula, etc). A stale cache file with an old version gets treated as a
# miss and refetched, instead of silently serving numbers from a previous
# implementation for the rest of the day.
PIVOT_CACHE_VERSION = 3  # v3: rollover switched from 8:40am CT guess to 5:00pm ET (standard forex/CME settlement convention)

# Kalshi asset symbol -> Yahoo Finance ticker. HYPE is a newer listing with a
# numeric suffix on Yahoo rather than the plain "HYPE-USD" you'd expect.
ASSET_TO_YAHOO = {
    "BTC": "BTC-USD",
    "ETH": "ETH-USD",
    "SOL": "SOL-USD",
    "HYPE": "HYPE32196-USD",
    "BNB": "BNB-USD",
    "ZEC": "ZEC-USD",
}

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
            log.info(f"[DRY RUN] Would place V2 order: {body}")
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
# Fetches the previous completed daily candle (High/Low/Close) for each crypto
# from Yahoo Finance, computes the standard floor-trader Pivot/R1/S1, caches it
# to a JSON file (once per calendar day), and compares it against a fresh live
# price to decide whether the market is "Pinned" (Mode 0) between S1 and R1, or
# has broken out "Choppy" (Mode 1).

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


def _pivot_cache_path(yahoo_ticker):
    safe_name = yahoo_ticker.replace('^', 'IDX_').replace('/', '_').replace('*', '_')
    return os.path.join(PIVOT_CACHE_DIR, f'{safe_name}_pivot.json')


def compute_pivot_levels(high, low, close):
    """Standard floor-trader daily pivot. Returns (pivot, r1, s1)."""
    pivot = (high + low + close) / 3
    r1 = 2 * pivot - low
    s1 = 2 * pivot - high
    return pivot, r1, s1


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


# Barchart's crypto pivot data rolls over on its own schedule rather than UTC
# midnight. 5:00 PM America/New_York (17:00 ET) is the standard forex/CME daily
# settlement rollover used by most financial data vendors -- a much better-
# grounded guess than the earlier 8:40am CT chart-refresh-lag note. Still a
# best-effort approximation, not a confirmed exact spec from Barchart.
BARCHART_ROLLOVER_TZ = ZoneInfo("America/New_York")
BARCHART_ROLLOVER_HOUR = 17
BARCHART_ROLLOVER_MINUTE = 0


def _bucket_into_barchart_days(timestamps, highs, lows, closes):
    """Groups Yahoo hourly bars into custom trading-day buckets that roll over
    at BARCHART_ROLLOVER_HOUR:MINUTE America/New_York (instead of UTC midnight).
    Returns {date: {'high','low','close'}} keyed by the trading-day's date,
    where 'close' is the close of the LAST bar in that bucket."""
    buckets = {}
    for ts, h, l, c in zip(timestamps, highs, lows, closes):
        if h is None or l is None or c is None:
            continue
        dt_local = datetime.fromtimestamp(ts, tz=timezone.utc).astimezone(BARCHART_ROLLOVER_TZ)
        cutoff = dt_local.replace(hour=BARCHART_ROLLOVER_HOUR, minute=BARCHART_ROLLOVER_MINUTE, second=0, microsecond=0)
        trading_date = dt_local.date() if dt_local >= cutoff else (dt_local - timedelta(days=1)).date()
        b = buckets.get(trading_date)
        if b is None:
            buckets[trading_date] = {'high': h, 'low': l, 'close': c, 'last_ts': ts}
        else:
            b['high'] = max(b['high'], h)
            b['low'] = min(b['low'], l)
            if ts >= b['last_ts']:
                b['close'] = c
                b['last_ts'] = ts
    return buckets


def fetch_daily_pivot_source(yahoo_ticker):
    """Pulls hourly bars over the last 15 days and buckets them into custom
    trading days (see _bucket_into_barchart_days). Returns (prev_hlc,
    last5_closes):
      - prev_hlc = (high, low, close) of the most recent FULLY COMPLETED
        trading-day bucket -- used for the classic pivot.
      - last5_closes = the 5 most recent FULLY COMPLETED trading-day closes
        (oldest-first) -- used for the Barchart-style standard-deviation bands.
    Same single Yahoo request as before (just a bigger/finer-grained payload,
    not more frequent calls) -- doesn't change the rate-limit footprint.
    """
    result = _fetch_yahoo_chart(yahoo_ticker, rng='15d', interval='60m')
    timestamps = result.get('timestamp') or []
    quotes = result['indicators']['quote'][0]
    buckets = _bucket_into_barchart_days(
        timestamps, quotes.get('high', []), quotes.get('low', []), quotes.get('close', [])
    )
    dates_sorted = sorted(buckets.keys())
    if len(dates_sorted) < 6:
        raise RuntimeError(f"Not enough hourly-bucketed trading days for {yahoo_ticker!r} to compute pivot/SD bands.")
    completed_dates = dates_sorted[:-1]  # drop today's still-forming bucket
    prev = buckets[completed_dates[-1]]
    prev_hlc = (prev['high'], prev['low'], prev['close'])
    last5_closes = [buckets[d]['close'] for d in completed_dates[-5:]]
    return prev_hlc, last5_closes


def compute_std_dev_bands(closes):
    """Barchart's Trader's Cheat Sheet 'Price N Standard Deviation' methodology,
    reverse-verified against a live Barchart screenshot (matches to the cent):
      Average = mean of the last 5 closes
      SD1 = sqrt( sum((close - Average)^2) / (n - 1) )       -- n=5, so /4
      Resistance_N = Average + SD1 * sqrt(N)
      Support_N    = Average - SD1 * sqrt(N)
    Note this is NOT a plain "N times sigma" Bollinger-style band -- Barchart
    scales by sqrt(N), which is what the "multiply sum-of-squares by N, then
    take one sqrt" steps on their methodology page work out to.
    Returns a dict with average, sd1, and resistance/support 1/2/3.
    """
    n = len(closes)
    avg = sum(closes) / n
    sum_sq = sum((c - avg) ** 2 for c in closes)
    sd1 = math.sqrt(sum_sq / (n - 1))
    return {
        'sd_average': avg,
        'sd1': sd1,
        'price_1sd_resistance': avg + sd1 * math.sqrt(1),
        'price_1sd_support': avg - sd1 * math.sqrt(1),
        'price_2sd_resistance': avg + sd1 * math.sqrt(2),
        'price_2sd_support': avg - sd1 * math.sqrt(2),
        'price_3sd_resistance': avg + sd1 * math.sqrt(3),
        'price_3sd_support': avg - sd1 * math.sqrt(3),
    }


def fetch_live_price(yahoo_ticker):
    """Lightweight current-price fetch. Prefers the chart 'meta' quote; falls
    back to the last non-null 1-minute close if meta is missing it."""
    result = _fetch_yahoo_chart(yahoo_ticker, rng='1d', interval='1m')
    price = (result.get('meta') or {}).get('regularMarketPrice')
    if price is not None:
        return float(price)
    closes = [c for c in result['indicators']['quote'][0].get('close', []) if c is not None]
    return float(closes[-1]) if closes else None


def get_daily_pivot(asset_symbol):
    """Returns a dict with both the classic pivot/R1/S1 (kept for reference/
    logging) AND the Barchart Price-1/2/3-SD Resistance/Support bands (the
    ones actually used to gate ClockMode), for the given crypto asset symbol
    (e.g. 'BTC'). Uses today's cached file if present AND it was written by
    the current PIVOT_CACHE_VERSION, otherwise fetches fresh and writes the
    cache (so a mid-day code update to the calculation logic doesn't get
    silently masked by yesterday's -- or this morning's -- stale cache)."""
    yahoo_ticker = ASSET_TO_YAHOO.get(asset_symbol)
    if not yahoo_ticker:
        return None
    today_str = datetime.now().strftime('%Y-%m-%d')
    path = _pivot_cache_path(yahoo_ticker)
    if os.path.isfile(path):
        try:
            with open(path, 'r') as f:
                cached = json.load(f)
            if (cached.get('date') == today_str
                    and cached.get('cache_version') == PIVOT_CACHE_VERSION
                    and 'price_1sd_support' in cached):
                return cached
        except (json.JSONDecodeError, OSError):
            pass  # fall through and refetch

    (high, low, close), last5_closes = fetch_daily_pivot_source(yahoo_ticker)
    pivot, r1, s1 = compute_pivot_levels(high, low, close)
    sd_bands = compute_std_dev_bands(last5_closes)
    data = {
        'date': today_str, 'cache_version': PIVOT_CACHE_VERSION,
        'pivot': pivot, 'r1': r1, 's1': s1,
        'prev_high': high, 'prev_low': low, 'prev_close': close,
        **sd_bands,
    }
    try:
        os.makedirs(PIVOT_CACHE_DIR, exist_ok=True)
        with open(path, 'w') as f:
            json.dump(data, f)
    except OSError as e:
        log.warning(f"Could not write pivot cache for {asset_symbol}: {e}")
    return data


def determine_clock_mode(asset_symbol):
    """Returns (mode, detail_dict). mode is 0 (Pinned) ONLY if the live price
    is inside BOTH ranges at once -- the classic pivot's S1..R1 AND the
    Barchart Price-1-SD Support..Resistance. Mode is 1 (Choppy) if price is
    outside either one. Concretely this means:
        effective_support    = max(S1_classic, S1_std)
        effective_resistance = min(R1_classic, R1_std)
        Pinned only if effective_support <= live_price <= effective_resistance
    If the two ranges don't overlap at all (effective_support > effective_
    resistance), there's no price that could satisfy "inside both" -- that
    cycle is always Choppy regardless of where price sits.
    Falls back to DEFAULT_CLOCK_MODE (with detail=None) if the pivot or live
    price can't be fetched this cycle -- doesn't block trading on a flaky
    network call."""
    if MANUAL_CLOCK_MODE_OVERRIDE is not None:
        return MANUAL_CLOCK_MODE_OVERRIDE, None
    yahoo_ticker = ASSET_TO_YAHOO.get(asset_symbol)
    if not yahoo_ticker:
        return DEFAULT_CLOCK_MODE, None
    try:
        pivot_data = get_daily_pivot(asset_symbol)
        live_price = fetch_live_price(yahoo_ticker)
        if pivot_data is None or live_price is None:
            return DEFAULT_CLOCK_MODE, None

        eff_support = max(pivot_data['s1'], pivot_data['price_1sd_support'])
        eff_resistance = min(pivot_data['r1'], pivot_data['price_1sd_resistance'])
        ranges_overlap = eff_support <= eff_resistance
        mode = 0 if (ranges_overlap and eff_support <= live_price <= eff_resistance) else 1

        detail = {
            'live_price': live_price, 'ranges_overlap': ranges_overlap,
            'effective_support': eff_support, 'effective_resistance': eff_resistance,
            **pivot_data,
        }
        return mode, detail
    except Exception as e:
        log.warning(f"Clock mode auto-detect failed for {asset_symbol} ({yahoo_ticker}): {e}")
        return DEFAULT_CLOCK_MODE, None


SR_PROXIMITY_ZONE_FRACTION = 0.36  # each outer zone (near support / near resistance) is this
                                   # fraction of the band width; e.g. 0.4 = 2/5ths on each end,
                                   # leaving a 1/5th-wide middle zone with no restriction.
                                   # Must be < 0.5 (otherwise the two zones overlap/swallow the middle).


def sr_proximity_bias(mode_detail):
    """Only meaningful for a window already classified Pinned (Mode 0). Splits that
    window's effective_support..effective_resistance band -- the same band
    determine_clock_mode used to call it Pinned in the first place -- into three
    zones sized by SR_PROXIMITY_ZONE_FRACTION (currently 2/5ths on each end, 1/5th
    middle), and returns which side (if any) is allowed to enter based on where
    live_price sits in it:
        "down_only" -- upper zone, price sitting close to resistance
        "up_only"   -- lower zone, price sitting close to support
        None        -- middle zone: no restriction, or detail/band unusable
    Deliberately conservative: returns None (no restriction) rather than raising
    if mode_detail is missing, the bands didn't overlap, or the band is degenerate
    (support >= resistance) -- those cases shouldn't reach here since they'd have
    been classified Choppy already, but this stays defensive rather than assuming."""
    if not mode_detail or not mode_detail.get('ranges_overlap'):
        return None
    support = mode_detail['effective_support']
    resistance = mode_detail['effective_resistance']
    live = mode_detail['live_price']
    band = resistance - support
    if band <= 0:
        return None
    zone = band * SR_PROXIMITY_ZONE_FRACTION
    if live >= resistance - zone:
        return "down_only"   # upper zone -- near resistance, favor Down (no) bets
    elif live <= support + zone:
        return "up_only"     # lower zone -- near support, favor Up (yes) bets
    return None               # middle zone -- no additional restriction


def new_trade_record(ticker, side, seg, entry_price_cents, contracts, stop_cents):
    """A single round-trip trade's essentials -- no per-poll time ticks, just the
    buy/stop/limit-sell facts and (once known) the exit outcome. Filled in further
    when the position closes (stop, limit-sell, or settlement)."""
    return {
        "ticker": ticker,
        "asset": asset_symbol(ticker),
        "side": "Up" if side == "yes" else "Down",
        "segment": seg["label"],
        "entry_time": datetime.now(timezone.utc).isoformat(),
        "entry_price_cents": entry_price_cents,
        "contracts": contracts,
        "cost_dollars": round(contracts * (entry_price_cents / 100.0), 4),
        "stop_cents": stop_cents,
        "limit_sell_cents": seg["limit_sell"],
        "exit_time": None,
        "exit_reason": None,   # "stop" | "trend_stop" | "limit_sell" | "settlement_win" | "settlement_loss"
        "exit_price_cents": None,
        "proceeds_dollars": None,
        "pnl_dollars": None,
    }


def close_trade_record(record, exit_reason, exit_price_cents, proceeds_dollars):
    record["exit_time"] = datetime.now(timezone.utc).isoformat()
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
        "session_start": session_start_time.isoformat(),
        "session_end": session_end_time.isoformat(),
        "starting_balance": round(session_start_balance, 2),
        "ending_balance": round(paper_balance, 2),
        "net_pnl": round(paper_balance - session_start_balance, 2),
        "rate_limit_hits": rate_limit_hit_count,
        "trade_tally": tally_trade_kinds(trade_log),
        "segments_mode0_pinned": SEGMENTS_MODE0,
        "segments_mode1_choppy": SEGMENTS_MODE1,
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
        alphaMin, betaEnt = 5, 2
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


def position_size(balance_dollars, price_cents):
    """Contracts = sqrt(balance) dollars worth, converted to contract count."""
    dollars_to_spend = math.sqrt(balance_dollars)
    price_dollars = price_cents / 100.0
    if price_dollars <= 0:
        return 0
    count = int(dollars_to_spend / price_dollars)
    return max(MIN_CONTRACTS, min(count, MAX_CONTRACTS))


def run():
    client = KalshiClient(API_KEY_ID, PRIVATE_KEY_PATH)
    open_positions = {}       # ticker -> Position (still active, being monitored)
    pending_settlement = {}   # ticker -> Position (market closed, result not yet confirmed)
    window_mode = {}          # ticker -> (mode_num, MODE_CONFIG[mode_num]) -- determined once per window,
                               # the first cycle a given 15-min market ticker is seen, then held fixed
                               # for that window's lifetime (mirrors how stop/limit lock in at entry).
    window_sr_bias = {}       # ticker -> "up_only" / "down_only" / None -- optional S/R proximity bias
                               # (see ENABLE_SR_PROXIMITY_BIAS), set alongside window_mode, same lifetime.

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
                log.info("Second Enter press -- confirming shutdown, saving report now.",
                         extra={"quiet_exempt": True})
                manual_stop_requested.set()
                return
            else:
                _quiet_state["until"] = now + ENTER_QUIET_WINDOW_SECONDS
                log.info(f"Enter pressed -- muting routine logging for {ENTER_QUIET_WINDOW_SECONDS}s "
                         f"(entries/stops/limit-sells/settlements still shown). Press Enter again within "
                         f"{ENTER_QUIET_WINDOW_SECONDS}s to end the session, or wait to resume normal logging.",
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
        parts = " | ".join(
            f"{a} (in {format_money(s['in'])}: out {format_money(s['out'])}: net {format_money(s['in']+s['out'])})"
            for a, s in asset_stats.items()
        )
        net_total = paper_balance - prev_balance
        log.info(f"[ {parts} ] Prev Bal: ${prev_balance:.2f} | NET: {format_money(net_total)} | New Bal: ${paper_balance:.2f} "
                 f"| Rate-limit hits this session: {client.rate_limit_hit_count}", extra={"quiet_exempt": quiet_exempt})
        last_shown_balance = paper_balance

    mode_note = ("MANUAL override -> always Mode " + str(MANUAL_CLOCK_MODE_OVERRIDE)
                 if MANUAL_CLOCK_MODE_OVERRIDE is not None else "AUTO (daily pivot S1/R1 per crypto)")
    log.info(f"Starting bot...DRY_RUN={DRY_RUN}. MaxSpread={MAX_ENTRY_SPREAD_CENTS}c. ClockMode: {mode_note}. Time-phased scales:")
    for mode_num, cfg in MODE_CONFIG.items():
        log.info(f" -- Mode {mode_num} ({cfg['label']}): regression_buy={cfg['regression_buy']} "
                 f"regression_sell={cfg['regression_sell']} dynamic_stop={cfg['dynamic_stop']}")
        for seg in cfg["segments"]:
            if cfg["dynamic_stop"]:
                example_stop = compute_stop_cents(seg, (seg["buy_min"] + seg["buy_max"]) // 2, True)
                stop_str = f"stop=avg(entry, {seg['buy_min']-1}c) [e.g. ~{example_stop}c at mid-range entry]"
            else:
                stop_str = f"stop {seg['stop']}c"
            log.info(f"    [{seg['label']}] {seg['elapsed_min']//60}-{seg['elapsed_max']//60}min: "
                     f"buy {seg['buy_min']}-{seg['buy_max']}c, {stop_str}, limit_sell {seg['limit_sell']}c")
    log.info(f"Starting paper balance: ${paper_balance:.2f} | Kill switch floor ({MAX_DAILY_LOSS_PCT}% max loss): ${kill_switch_floor:.2f}")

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
                     f"resuming normal logging.", extra={"quiet_exempt": True})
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

            # --- Consensus pre-pass: determine each newly-fresh ticker's raw ClockMode
            # FIRST, before any trading logic runs, then apply a cross-asset override: if
            # 2 or more assets read Choppy this cycle, force ALL of them (including any
            # that individually read Pinned) to Choppy too. Crypto assets are highly
            # correlated, so when multiple simultaneously go Choppy it's more likely a
            # market-wide regime shift than one asset sitting alone as noise on its own
            # S1/R1 boundary -- a lone Pinned outlier in that situation is more likely the
            # noisy read than the other N-1 agreeing Choppy assets are.
            pending_new_modes = {}  # ticker -> (raw_mode_num, mode_detail)
            for m in markets:
                ticker = m["ticker"]
                status = m.get("status")
                secs_left = seconds_remaining(m)
                is_fresh = secs_left is not None and secs_left > 5
                if status == "active" and is_fresh and ticker not in window_mode:
                    pending_new_modes[ticker] = determine_clock_mode(asset_symbol(ticker))

            choppy_count = sum(1 for mode_num, _ in pending_new_modes.values() if mode_num == 1)
            consensus_forced = choppy_count >= 5
            for ticker, (raw_mode_num, mode_detail) in pending_new_modes.items():
                final_mode_num = 1 if consensus_forced else raw_mode_num
                mode_cfg = MODE_CONFIG[final_mode_num]
                window_mode[ticker] = (final_mode_num, mode_cfg)
                sr_bias = (sr_proximity_bias(mode_detail)
                           if (ENABLE_SR_PROXIMITY_BIAS and final_mode_num == 0) else None)
                window_sr_bias[ticker] = sr_bias
                forced_note = (f" [CONSENSUS OVERRIDE: {choppy_count}/{len(pending_new_modes)} assets Choppy this cycle -- forcing Choppy]"
                               if consensus_forced and final_mode_num != raw_mode_num else "")
                sr_bias_note = f" [SR proximity bias: {sr_bias}]" if sr_bias else ""
                if mode_detail is not None:
                    overlap_note = "" if mode_detail['ranges_overlap'] else " [bands don't overlap -- forced Choppy]"
                    log.info(f"{display_ticker(ticker)} ClockMode -> {final_mode_num} ({mode_cfg['label']}){overlap_note}{forced_note}{sr_bias_note}: "
                             f"live={mode_detail['live_price']:.4f} vs "
                             f"effective_support={mode_detail['effective_support']:.4f} / effective_resistance={mode_detail['effective_resistance']:.4f} "
                             f"[classic S1={mode_detail['s1']:.4f} R1={mode_detail['r1']:.4f} "
                             f"| 1SD_Sup={mode_detail['price_1sd_support']:.4f} 1SD_Res={mode_detail['price_1sd_resistance']:.4f}]")
                else:
                    log.info(f"{display_ticker(ticker)} ClockMode -> {final_mode_num} ({mode_cfg['label']}){forced_note} "
                             f"[fallback -- pivot/live-price fetch unavailable this cycle]")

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
                    window_mode[ticker] = (mode_num, MODE_CONFIG[mode_num])
                    window_sr_bias[ticker] = (sr_proximity_bias(mode_detail)
                                               if (ENABLE_SR_PROXIMITY_BIAS and mode_num == 0) else None)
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
                                 extra={"quiet_exempt": True, "lead_text": f"Stop triggered on {display_ticker(ticker)}"})
                        client.place_market_order(ticker, "sell", pos.side, pos.contracts, current_bid)
                        proceeds = pos.contracts * (current_bid / 100.0)  # actual sellable price
                        close_trade_record(pos.trade_record, "stop", current_bid, proceeds)
                        record_flow(ticker, out_amt=proceeds)
                        print_summary(quiet_exempt=True)
                        open_positions.pop(ticker, None)
                    elif trend_reversed:
                        log.info(f"({side_label}, {pos.segment_label} entry): "
                                 f"regression flipped to '{reg_dir_sell}' against the position (mid={current_mid:.1f}c)",
                                 extra={"quiet_exempt": True, "lead_text": f"Trend stop triggered on {display_ticker(ticker)}"})
                        client.place_market_order(ticker, "sell", pos.side, pos.contracts, current_bid)
                        proceeds = pos.contracts * (current_bid / 100.0)
                        close_trade_record(pos.trade_record, "trend_stop", current_bid, proceeds)
                        record_flow(ticker, out_amt=proceeds)
                        print_summary(quiet_exempt=True)
                        open_positions.pop(ticker, None)
                    elif current_bid >= pos.limit_sell_cents:
                        log.info(f"({side_label}, {pos.segment_label} entry): "
                                 f"bid={current_bid}c >= limit {pos.limit_sell_cents}c",
                                 extra={"quiet_exempt": True, "lead_text": f"Limit sell (take-profit) triggered on {display_ticker(ticker)}"})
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

                # Optional S/R proximity bias (ENABLE_SR_PROXIMITY_BIAS), Pinned windows only,
                # locked in at window-open (see window_sr_bias). Additional filter on top of the
                # regression gate above, not a replacement -- a side still has to pass reg_dir_buy
                # too. "down_only" vetoes yes entries, "up_only" vetoes no entries, None leaves
                # both untouched.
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
                    count = position_size(paper_balance, triggered_ask)
                    if count < MIN_CONTRACTS:
                        log.info(f"Skipping {display_ticker(ticker)}: balance too low for min position size")
                        continue
                    label = "Up" if triggered_side == "yes" else "Down"
                    stop_cents_for_pos = compute_stop_cents(seg, triggered_ask, mode_cfg["dynamic_stop"])
                    log.info(f"[Mode {mode_num}/{mode_cfg['label']}, "
                             f"{label}, {seg['label']}, reg={reg_dir_buy}]: "
                             f"mid={(yes_mid if triggered_side=='yes' else no_mid):.1f}c, paying ask={triggered_ask}c, "
                             f"buying {count} contracts | stop={stop_cents_for_pos}c limit_sell={seg['limit_sell']}c",
                             extra={"quiet_exempt": True, "lead_text": f"Entry triggered on {display_ticker(ticker)}"})
                    client.place_market_order(ticker, "buy", triggered_side, count, triggered_ask)
                    open_positions[ticker] = Position(
                        ticker, triggered_side, count, triggered_ask,
                        stop_cents=stop_cents_for_pos, limit_sell_cents=seg["limit_sell"], segment_label=seg["label"],
                    )
                    record = new_trade_record(ticker, triggered_side, seg, triggered_ask, count, stop_cents_for_pos)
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
    client = KalshiClient(API_KEY_ID, PRIVATE_KEY_PATH)
    discover_crypto_series(client)

    run()
