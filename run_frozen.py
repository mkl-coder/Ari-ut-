# ARI-UT frozen-rule verification: standalone version (GitHub Actions, a PC, or a VPS). No Colab, no Drive.
# Needs Python 3.9+ and:  pip install beautifulsoup4
# Environment variables (all optional):
#   ARI_UT_DIR  folder for saved data (default: ari_ut_data next to this file)
#   ARI_SLICE   "start,end" = which leagues of LEAGUES to scrape in this run (default: all). Others are read from saved results only.
import os
import io
import contextlib
HERE_DIR = os.environ.get("ARI_UT_DIR") or os.path.join(os.path.dirname(os.path.abspath(__file__)), "ari_ut_data")
os.makedirs(HERE_DIR, exist_ok=True)
os.environ["ARI_UT_DIR"] = HERE_DIR
os.environ.setdefault("ARI_SLICE", "0,10000")
def backup_cache():
    pass   # nothing to back up: the cache is on the machine's own disk (GitHub Actions saves it with its cache step)


# ===== MODEL CODE (cell 2, unchanged) =====
# CELL 2: the model code (no changes needed here)
"""
ARI-UT SHOTS + FOULS - match TOTAL over / under, built on the Goal Intensity Index
===================================================================================
Colab: run the cells top to bottom (setup, code, then run_all()). selftest() is the offline test.

Same formula as the goals system (no xG gate), for SHOTS, FOULS and FIRST-HALF FOULS:

    I_total = 100 + 10 (SF_A + SF_B) + 20 (Vs_A + Vs_B) - 5 (CF_A + CF_B) - 15 (Vc_A + Vc_B)
    I_total <= 70  -> total UNDER      above 70, below 130 -> skip      I_total >= 130 -> total OVER

Variables (each -1, 0 or +1), per team, per stat:
    SF  scoring form    avg of the stat the team PRODUCES, last 5 matches   (shots taken / fouls committed)
    CF  conceding form  avg of the stat the team ALLOWS, last 5 matches     (shots conceded / fouls suffered)
    Vs  venue version of SF: only this team's matches at today's venue (home team = home games)
    Vc  venue version of CF
  SF and Vs:  top third of the league +1, bottom third -1, else 0
  CF and Vc:  FLIPPED (as in goals): bottom third +1, top third -1, else 0
  Vs and Vc use THIS SEASON ONLY: every match at that venue since the season's start date
  (read from ESPN). SF and CF use the last 5 matches. There is no top-up from last season, so a
  team with under 5 matches this season gets no index.
  The thirds are each league's own: form is ranked against every team's season average,
  and venue against every team's home (or away) average. Venue needs 3+ matches there.

Blocks (same as goals; first-half fouls only when form AND venue both contradict): an OVER is blocked if either team has SF < 0, CF > 0, Vs < 0 or Vc > 0.
An UNDER is blocked if either team has SF > 0, CF < 0, Vs > 0 or Vc < 0.

Lines: from the league's own match totals. OVER line = the high point of the low third
(rounded down to x.5). UNDER line = the high point of the middle third (rounded up to x.5).

Data: ESPN only (free, no credits). This file is self-contained. The first run for a league
walks back day by day and fetches each finished match once (a few minutes); after that it
only fetches new days. Matches are cached in an 'espn_cache' folder next to this file.
Referee: ESPN names the referee in each match. His average fouls (matches BEFORE the game only) is placed on the
league's LOW / MID / HIGH range for that market and used as the LAST filter: an OVER wants a HIGH referee,
an UNDER wants a LOW one. Player unavailability is checked by hand.
"""

import os
import sys
import math
import random
from statistics import pstdev
import re
import difflib
import html
import unicodedata
from bs4 import BeautifulSoup
from datetime import datetime, timedelta, timezone

# ─────────────────────────────────────────────
# SETTINGS (edit here)
# ─────────────────────────────────────────────

RUN_LEAGUES = [              # top 9 leagues (ESPN codes, or keys from LEAGUE_CODES below)
    "eng.1",                 # Premier League, England
    "ita.1",                 # Serie A, Italy
    "esp.1",                 # LaLiga, Spain
    "ger.1",                 # Bundesliga, Germany
    "fra.1",                 # Ligue 1, France
    "por.1",                 # Liga Portugal Betclic, Portugal
    "bel.1",                 # Belgian Pro League, Belgium
    "ned.1",                 # Eredivisie, Netherlands
    "tur.1",                 # Trendyol Super Lig, Turkiye
    "uefa.champions",        # UEFA Champions League (own thirds, venue minimum 2)
    "uefa.europa",           # UEFA Europa League (own thirds, venue minimum 2)
]
REPORTS_DIR = "ari_ut_shots_fouls_reports"   # folder next to this file, same place as espn_cache
SAVE_PICKS = True            # write every qualifying forecast to a picks file next to this script
DAYS_AHEAD = 7               # upcoming fixtures: today plus the next 7 days
HISTORY_DAYS = 120           # fallback only: used if ESPN does not report the season's start date
MAX_HISTORY_DAYS = 400       # never read further back than this
FORM_WINDOW = 5              # last N matches for SF / CF
MIN_FORM = 5                 # a team needs this many matches or it gets no index
MIN_VENUE = 3                # venue variables score 0 below this many matches at the venue
MIN_VENUE_UEFA = 2           # same rule for the UEFA competitions, where teams have only a few matches
UEFA_CODES = ("uefa.champions", "uefa.europa")
_venue_min = MIN_VENUE       # set per league by use_league_rules()


def use_league_rules(code):
    """UEFA competitions use the lower venue minimum, every other league the normal one."""
    global _venue_min
    _venue_min = MIN_VENUE_UEFA if code in UEFA_CODES else MIN_VENUE
LOW_PCT, HIGH_PCT = 33, 67   # the thirds

W_SF, W_VS, W_CF, W_VC = 10, 20, 5, 15
I_BASE, I_LOW, I_HIGH = 100, 70, 130

KINDS = ("shots", "fouls", "fouls1h")
LABELS = {"shots": "SHOTS", "fouls": "FOULS", "fouls1h": "1H FOULS"}
FH_TOLERANCE = 2   # commentary foul count may differ this much from the official match total, per team

# ─────────────────────────────────────────────
# ESPN ACCESS (free public JSON, no key, no credits). Self-contained: this file needs no other ARI-UT file.
# The match cache lives in an 'espn_cache' folder next to this file; matches fetched by the older
# ESPN probe are reused automatically if that folder is still there.
# ─────────────────────────────────────────────

import json
import time
import urllib.request
import urllib.error

BASE = "https://site.api.espn.com/apis/site/v2/sports/soccer"

HERE = os.environ.get("ARI_UT_DIR") or os.getcwd()   # set by the Colab setup cell (Drive folder or /content/ari_ut)
os.makedirs(HERE, exist_ok=True)

CACHE_DIR = os.path.join(HERE, "espn_cache")

PAUSE_SECS = 0.6

CACHE_VERSION = 4   # 4 = also stores the referee name (old saved matches are fetched again once)

# ESPN league codes (some are guesses; a wrong code just shows an error for that league)
LEAGUE_CODES = {
    "premier_league":       "eng.1",
    "championship":         "eng.2",
    "efl_league_one":       "eng.3",
    "efl_league_two":       "eng.4",
    "la_liga":              "esp.1",
    "la_liga2":             "esp.2",
    "serie_a":              "ita.1",
    "serie_b":              "ita.2",
    "bundesliga":           "ger.1",
    "bundesliga_2":         "ger.2",
    "ligue_1":              "fra.1",
    "ligue_2":              "fra.2",
    "eredivisie":           "ned.1",
    "primeira_liga":        "por.1",
    "belgian_pro_league":   "bel.1",
    "scottish_premiership": "sco.1",
    "super_lig":            "tur.1",
    "champions_league":     "uefa.champions",
    "europa_league":        "uefa.europa",
    "swiss_super_league":   "sui.1",
    "austrian_bundesliga":  "aut.1",
    "greek_super_league":   "gre.1",
    "danish_superliga":     "den.1",
    "allsvenskan":          "swe.1",
    "eliteserien":          "nor.1",
    "mls":                  "usa.1",
    "nwsl":                 "usa.nwsl",
    "brasileirao_a":        "bra.1",
    "brasileirao_b":        "bra.2",
}

STAT_RULES = {
    "shots": {
        "exact":   ("totalShots", "shots", "shotsTotal"),
        "include": ("shot",),
        "exclude": ("target", "off", "block", "against", "faced", "inside",
                    "outside", "penalty", "pct", "percent", "accuracy"),
    },
    "fouls": {
        "exact":   ("foulsCommitted", "fouls", "foulsTotal"),
        "include": ("foul",),
        "exclude": ("suffered", "won", "drawn", "against"),
    },
}

def _get(url, retries=4):
    """GET + JSON with backoff. Network blips (SSL EOF, resets, timeouts) are retried."""
    last = None
    for attempt in range(retries + 1):
        try:
            req = urllib.request.Request(url, headers={
                "User-Agent": "Mozilla/5.0 ari-ut-probe",
                "Accept": "application/json",
                "Connection": "close"})          # fresh connection each time; avoids stale-socket EOFs
            with urllib.request.urlopen(req, timeout=30) as resp:
                data = json.loads(resp.read().decode("utf-8"))
            time.sleep(PAUSE_SECS)
            return data
        except urllib.error.HTTPError as e:
            last = f"HTTP {e.code}"
            if e.code in (400, 404):
                break                      # wrong code / no such page: retrying will not help
        except Exception as e:             # SSL EOF, connection reset, timeout, bad JSON
            last = str(e)
        if attempt < retries:
            time.sleep(1.5 * (2 ** attempt))   # 1.5s, 3s, 6s, 12s
    raise ConnectionError(f"{url} -> {last}")


def _event_rows(data):
    """Scoreboard JSON -> [(date, id, shortName)] for finished matches only."""
    rows = []
    for ev in data.get("events", []):
        st = (ev.get("status") or {}).get("type") or {}
        if st.get("completed") or st.get("state") == "post":
            rows.append((ev.get("date", ""), str(ev.get("id")), ev.get("shortName", "")))
    return rows


def _cached_rows(code, key, settled, loader):
    """Rows for one window; a window that ended 2+ days ago can no longer change, so cache it."""
    os.makedirs(CACHE_DIR, exist_ok=True)
    path = os.path.join(CACHE_DIR, f"{code}_{key}.json")
    if settled and os.path.exists(path):
        with open(path, "r", encoding="utf-8") as f:
            return [tuple(r) for r in json.load(f)]
    rows = loader()
    if settled:
        with open(path, "w", encoding="utf-8") as f:
            json.dump(rows, f)
    return rows


def parse_players(js):
    """Per-player rows from ESPN's rosters, if the summary has them."""
    out = []
    for r in js.get("rosters") or []:
        team = (r.get("team") or {}).get("displayName")
        for p in r.get("roster") or []:
            ath = p.get("athlete") or {}
            stats = {}
            for s in p.get("stats") or []:
                key = s.get("name") or s.get("abbreviation") or s.get("label")
                if key:
                    stats[key] = s.get("displayValue", s.get("value"))
            pos = (p.get("position") or ath.get("position") or {})
            out.append({"team": team, "name": ath.get("displayName"),
                        "pos": pos.get("abbreviation") if isinstance(pos, dict) else None,
                        "starter": bool(p.get("starter")),
                        "subbedIn": bool(p.get("subbedIn")),
                        "subbedOut": bool(p.get("subbedOut")),
                        "stats": stats})
    return out


_FOUL_RE = re.compile(r"^(?:Foul by|Hand ?ball by|Penalty conceded by)\b[^(]*\(([^)]+)\)", re.I)


def parse_commentary_fouls(js):
    """ESPN text commentary -> {team: [first-half fouls, all fouls]}.
    None if there is no commentary, or a foul line does not say which half it was in."""
    out = {}
    for item in js.get("commentary") or []:
        m = _FOUL_RE.match((item.get("text") or "").strip())
        if not m:
            continue
        half = ((item.get("play") or {}).get("period") or {}).get("number")
        if half is None:                                   # fall back to the clock: 45'+2' is still 1st half
            clock = re.match(r"\s*(\d+)", str((item.get("time") or {}).get("displayValue") or ""))
            if not clock:
                return None
            half = 1 if int(clock.group(1)) <= 45 else 2
        row = out.setdefault(m.group(1).strip(), [0, 0])
        row[0] += 1 if int(half) == 1 else 0
        row[1] += 1
    return out or None


def parse_summary(js):
    """Raw ESPN summary -> teams (stats + home/away) and players."""
    teams = []
    for t in (js.get("boxscore") or {}).get("teams", []):
        stats = {}
        for s in t.get("statistics", []):
            key = s.get("name") or s.get("label")
            if key:
                stats[key] = s.get("displayValue", s.get("value"))
        teams.append({"team": (t.get("team") or {}).get("displayName"),
                      "homeAway": t.get("homeAway"), "stats": stats})
    return {"v": CACHE_VERSION, "teams": teams, "players": parse_players(js),
            "foul_halves": parse_commentary_fouls(js), "ref": parse_referee(js)}


def get_match(code, event_id):
    """Parsed summary for one match; fetched once, then cached forever."""
    os.makedirs(CACHE_DIR, exist_ok=True)
    path = os.path.join(CACHE_DIR, f"{code}_{event_id}.json")
    if os.path.exists(path):
        with open(path, "r", encoding="utf-8") as f:
            cached = json.load(f)
        if cached.get("v") == CACHE_VERSION:
            return cached
    parsed = parse_summary(_get(f"{BASE}/{code}/summary?event={event_id}"))
    if parsed["teams"]:                    # never cache an empty box score
        with open(path, "w", encoding="utf-8") as f:
            json.dump(parsed, f, ensure_ascii=False)
    return parsed


def pick_stat(names, kind):
    """Which stat name in `names` is the shots / fouls stat? None if not found."""
    rule = STAT_RULES[kind]
    for ex in rule["exact"]:
        if ex in names:
            return ex
    found = sorted((n for n in names
                    if any(i in n.lower() for i in rule["include"])
                    and not any(x in n.lower() for x in rule["exclude"])), key=len)
    return found[0] if found else None


def _is_number(v):
    try:
        float(str(v).replace("%", "").strip())
        return True
    except (TypeError, ValueError):
        return False

# ─────────────────────────────────────────────
# MATH HELPERS
# ─────────────────────────────────────────────

def mean(xs):
    return sum(xs) / len(xs) if xs else 0.0


def quantile(values, p):
    v = sorted(values)
    if not v:
        return 0.0
    k = (len(v) - 1) * p / 100.0
    f = int(math.floor(k))
    c = min(f + 1, len(v) - 1)
    return v[f] + (v[c] - v[f]) * (k - f)


def cuts(values):
    """(low cut, high cut) = the 33rd and 67th percentile of the values."""
    return quantile(values, LOW_PCT), quantile(values, HIGH_PCT)


def disc(v, ct, flip=False):
    """+1 top third, -1 bottom third, 0 middle. flip=True for the conceding side."""
    lo, hi = ct
    if hi - lo < 1e-9:
        return 0
    s = 1 if v >= hi else -1 if v <= lo else 0
    return -s if flip else s


def half_down(v):
    return max(0.5, math.floor(v - 0.5 + 1e-9) + 0.5)


def half_up(v):
    return max(0.5, math.ceil(v - 0.5 - 1e-9) + 0.5)

# ─────────────────────────────────────────────
# MATCH RECORDS -> TEAM ROWS -> LEAGUE CUT-OFFS
# ─────────────────────────────────────────────

def match_record(date, parsed, shots_stat, fouls_stat):
    """One finished ESPN match -> {'date','home','away','shots':(h,a),'fouls':(h,a)} or None if incomplete."""
    teams = parsed.get("teams", [])
    if len(teams) != 2:
        return None
    by_side = {t.get("homeAway"): t for t in teams}
    if set(by_side) != {"home", "away"}:
        return None
    out = {"date": date, "home": by_side["home"]["team"], "away": by_side["away"]["team"]}
    for kind, stat in (("shots", shots_stat), ("fouls", fouls_stat)):
        vals = []
        for side in ("home", "away"):
            v = by_side[side]["stats"].get(stat)
            if not _is_number(v):
                return None
            vals.append(float(str(v).replace("%", "").strip()))
        out[kind] = tuple(vals)
    out["fouls1h"], out["fh_why"] = first_half_check(parsed, by_side, out["fouls"])
    out["stats"] = [by_side["home"]["stats"], by_side["away"]["stats"]]
    out["ref"] = parsed.get("ref")
    ros = roster_rows(parsed)
    rh, ra = roster_for(ros, by_side["home"]["team"]), roster_for(ros, by_side["away"]["team"])
    out["roster"] = (rh, ra)                           # every listed player: name, position, starter, came on, defensive contribution
    out["xi"] = (xi_names(rh), xi_names(ra))           # starting XI names, None if not a full eleven
    return out


def commentary_row(halves, team):
    """The team's [first half, total] from the commentary, allowing for a differently written name."""
    if team in halves:
        return halves[team]
    best = max(halves, key=lambda n: name_score(n, team), default=None)
    return halves[best] if best and name_score(best, team) >= 0.6 else None


def first_half_check(parsed, by_side, official):
    """-> ((home, away) first-half fouls or None, reason it is missing or '')."""
    halves = parsed.get("foul_halves") or {}
    if not halves:
        return None, "no usable commentary"
    found = [commentary_row(halves, by_side[side]["team"]) for side in ("home", "away")]
    # only two teams play: if one name is recognised, the other commentary entry is the opponent
    if len(halves) == 2 and (found[0] is None) != (found[1] is None):
        known = found[0] or found[1]
        other = next(row for row in halves.values() if row is not known)
        found = [row or other for row in found]
    vals = []
    for row, total in zip(found, official):
        if not row:
            return None, "team name not found in commentary"
        if abs(row[1] - total) > FH_TOLERANCE:
            return None, "commentary count disagrees with official total"
        vals.append(float(row[0]))
    return tuple(vals), ""


def first_half_fouls(parsed, by_side, official):
    return first_half_check(parsed, by_side, official)[0]


def build_rows(matches):
    """{team: [row, ...]} newest first. Row: venue, and for each kind (produced, allowed)."""
    rows = {}
    for m in sorted(matches, key=lambda x: x["date"], reverse=True):
        for side, other, venue in (("home", "away", "H"), ("away", "home", "A")):
            i, j = (0, 1) if side == "home" else (1, 0)
            row = {"date": m["date"], "venue": venue, "opp": m[other]}
            for kind in KINDS:
                v = m.get(kind)
                row[kind] = (v[i], v[j]) if v else None
            rows.setdefault(m[side], []).append(row)
    return rows


def league_cuts(rows):
    """{kind: {'for'|'against': {'all'|'H'|'A': (low, high)}}} from each team's own averages."""
    out = {}
    for kind in KINDS:
        out[kind] = {}
        for d, idx in (("for", 0), ("against", 1)):
            out[kind][d] = {}
            for scope in ("all", "H", "A"):
                need = MIN_FORM if scope == "all" else _venue_min
                avgs = []
                for team_rows in rows.values():
                    sel = [r[kind][idx] for r in team_rows if r[kind] and (scope == "all" or r["venue"] == scope)]
                    if len(sel) >= need:
                        avgs.append(mean(sel))
                out[kind][d][scope] = cuts(avgs) if len(avgs) >= 6 else None
    return out


# WHAT YOU BET (from the back-tests on last season and this one)
BET_KINDS = ("shots", "fouls", "fouls1h")      # the markets you bet
SUPPORT_REQUIRED = ("fouls", "fouls1h")   # both fouls markets must also pass the pass group; shots are index + block only
MIN_TEAM_GAMES = 10                   # no picks until both teams have played this many league matches (about early November)
USE_FURTHER_LINE = False              # the further line for strong picks did worse, so every pick uses the normal line
STRONG_OVER, STRONG_UNDER = 160, 40      # index this far out moves the line one boundary further


NO_STRONG_LINE = ("fouls1h",)             # first half always uses the normal line


def is_strong(pick, i, kind=None):
    if not USE_FURTHER_LINE or kind in NO_STRONG_LINE:
        return False
    return i >= STRONG_OVER if pick == "over" else i <= STRONG_UNDER


def pick_line(ln, pick, i, kind=None):
    """Normal: over the top of LOW / under the top of MID. Strong: over the top of MID / under the top of LOW."""
    if not is_strong(pick, i, kind):
        return ln[pick]
    return half_down(ln["mid_top"]) if pick == "over" else half_up(ln["low_top"])


def match_lines(matches):
    """Over / under line per kind from the league's own match totals."""
    out = {}
    for kind in KINDS:
        totals = [m[kind][0] + m[kind][1] for m in matches if m.get(kind)]
        if len(totals) < 20:
            out[kind] = None
            continue
        lo, hi = cuts(totals)
        out[kind] = {"over": half_down(lo), "under": half_up(hi), "low_top": lo, "mid_top": hi,
                     "min": min(totals), "max": max(totals)}
    return out


def team_vars(team_rows, venue, ct, kind):
    """SF / CF / Vs / Vc and the averages behind them. None when the team has too few matches."""
    team_rows = [r for r in team_rows if r[kind]]     # first half: only matches that have the split
    if len(team_rows) < MIN_FORM or any(ct[kind][d][s] is None for d in ("for", "against") for s in ("all", venue)):
        return None
    last = team_rows[:FORM_WINDOW]
    at = [r for r in team_rows if r["venue"] == venue]
    f_for, f_ag = mean([r[kind][0] for r in last]), mean([r[kind][1] for r in last])
    v_for, v_ag = (mean([r[kind][0] for r in at]), mean([r[kind][1] for r in at])) if len(at) >= _venue_min else (None, None)
    return {
        "SF": disc(f_for, ct[kind]["for"]["all"]),
        "CF": disc(f_ag, ct[kind]["against"]["all"], flip=True),
        "Vs": disc(v_for, ct[kind]["for"][venue]) if v_for is not None else 0,
        "Vc": disc(v_ag, ct[kind]["against"][venue], flip=True) if v_ag is not None else 0,
        "form_for": f_for, "form_against": f_ag, "venue_for": v_for, "venue_against": v_ag,
        "n": len(team_rows), "n_venue": len(at)}

# ─────────────────────────────────────────────
# THE INDEX
# ─────────────────────────────────────────────

def intensity(h, a):
    return (I_BASE + W_SF * (h["SF"] + a["SF"]) + W_VS * (h["Vs"] + a["Vs"])
            - W_CF * (h["CF"] + a["CF"]) - W_VC * (h["Vc"] + a["Vc"]))


def zone(i):
    i = round(i, 6)                 # 70.0000001 from float weights must still count as 70
    return "under" if i <= I_LOW else "over" if i >= I_HIGH else "skip"


def form_ok(h, a, z):
    if z == "over":
        return not (h["SF"] < 0 or a["SF"] < 0 or h["CF"] > 0 or a["CF"] > 0)
    if z == "under":
        return not (h["SF"] > 0 or a["SF"] > 0 or h["CF"] < 0 or a["CF"] < 0)
    return True


def venue_ok(h, a, z):
    if z == "over":
        return not (h["Vs"] < 0 or a["Vs"] < 0 or h["Vc"] > 0 or a["Vc"] > 0)
    if z == "under":
        return not (h["Vs"] > 0 or a["Vs"] > 0 or h["Vc"] < 0 or a["Vc"] < 0)
    return True


FIRST_HALF_BLOCK_BOTH_ONLY = ("fouls1h",)   # these markets are blocked only when form AND venue both contradict


def total_check(h, a, kind=None):
    """-> {'i', 'zone', 'pick' ('over'/'under'/None), 'note'}"""
    if h is None or a is None:
        return {"i": None, "zone": "n/a", "pick": None,
                "note": "a team has too few matches or no league cut-offs: no index"}
    i = intensity(h, a)
    z = zone(i)
    out = {"i": i, "zone": z, "pick": None, "note": ""}
    if z == "skip":
        out["note"] = "neutral zone (above 70, below 130): skip"
    elif kind in FIRST_HALF_BLOCK_BOTH_ONLY:
        if not form_ok(h, a, z) and not venue_ok(h, a, z):
            out["note"] = f"{z} zone, but form and venue both contradict it: blocked"
        else:
            out["pick"] = z
        return out
    elif not form_ok(h, a, z):
        out["note"] = f"{z} zone, but form contradicts it: blocked"
    elif not venue_ok(h, a, z):
        out["note"] = f"{z} zone, but venue contradicts it: blocked"
    else:
        out["pick"] = z
    return out

# ─────────────────────────────────────────────
# ESPN DATA
# ─────────────────────────────────────────────

def _today():
    return datetime.now(timezone.utc).date()


def resolve_code(text):
    t = text.strip()
    return LEAGUE_CODES.get(t, t)


def parse_season_start(data):
    """ESPN scoreboard JSON -> the current season's start date, or None."""
    for lg in data.get("leagues") or []:
        s = (lg.get("season") or {}).get("startDate")
        if s:
            try:
                return datetime.strptime(str(s)[:10], "%Y-%m-%d").date()
            except ValueError:
                continue
    return None


def season_start(code):
    try:
        return parse_season_start(_get(f"{BASE}/{code}/scoreboard"))
    except ConnectionError:
        return None


def _fmt_secs(s):
    m, s = divmod(int(max(0, s)), 60)
    h, m = divmod(m, 60)
    return f"{h}:{m:02d}:{s:02d}" if h else f"{m}:{s:02d}"


def _eta(t0, done, total, prefix=""):
    """'1:20 left, done about 14:35' from the pace of requests that really hit the network."""
    if total <= 0 or done >= total:
        return "done" if total > 0 else "all saved already"
    if done == 0:
        return "estimating time..."
    per = (time.time() - t0) / done
    left = per * (total - done)
    finish = datetime.now() + timedelta(seconds=left)
    return f"{prefix}{_fmt_secs(left)} left, done about {finish:%H:%M}"


def _match_cached(code, eid):
    path = os.path.join(CACHE_DIR, f"{code}_{eid}.json")
    if not os.path.exists(path):
        return False
    try:
        with open(path, "r", encoding="utf-8") as f:
            return json.load(f).get("v") == CACHE_VERSION
    except Exception:
        return False


WORKERS = 4                  # requests in flight at once (ESPN is public; keep this small)


def _parallel(fn, items):
    """fn over items with WORKERS threads, results in the same order."""
    from concurrent.futures import ThreadPoolExecutor
    with ThreadPoolExecutor(max_workers=WORKERS) as ex:
        return list(ex.map(fn, items))


def load_matches(code):
    """Finished matches of THIS SEASON with shots and fouls. -> (matches, gaps)."""
    today = _today()
    start = season_start(code)
    days_back = HISTORY_DAYS
    if start and 0 < (today - start).days:
        days_back = min(MAX_HISTORY_DAYS, (today - start).days + 1)
        print(f"    season started {start}: reading {days_back} days back")
    else:
        start = None
        print(f"    season start not found; using the last {HISTORY_DAYS} days instead")
    fmt = lambda d: d.strftime("%Y%m%d")

    def day_path(k):
        return os.path.join(CACHE_DIR, f"{code}_day_{fmt(today - timedelta(days=k))}.json")

    def fetch_day(k):
        day = today - timedelta(days=k)
        settled = k >= 2                   # yesterday is refetched: a late match may not have been final
        net = not (settled and os.path.exists(day_path(k)))
        try:
            return _cached_rows(code, f"day_{fmt(day)}", settled,
                                lambda: _event_rows(_get(f"{BASE}/{code}/scoreboard?dates={fmt(day)}"))), False, net
        except ConnectionError:
            return [], True, net

    # STEP 1: days, newest first, 10 at a time with WORKERS requests in parallel. Stop once 40 days in a row
    # have no matches after matches were found: that is the gap before the season (or a long break).
    net_total = sum(1 for k in range(1, days_back + 1) if k < 2 or not os.path.exists(day_path(k)))
    print(f"\n    STEP 1/3  find this season's finished matches: {days_back} days to check, "
          f"{net_total} not saved yet (saved days are instant)")
    t0 = time.time()
    rows, failed_days, empty_streak, net_done, k = [], 0, 0, 0, 1
    while k <= days_back:
        chunk = list(range(k, min(k + 10, days_back + 1)))
        for r, bad, net in _parallel(fetch_day, chunk):
            net_done += 1 if net else 0
            if bad:
                failed_days += 1
            elif r:
                rows += r
                empty_streak = 0
            else:
                empty_streak += 1
        k += 10
        print(f"      {min(k - 1, days_back)}/{days_back} days, {len(rows)} matches found   "
              f"{_eta(t0, net_done, net_total, 'up to ')}")
        if len(rows) >= 10 and empty_streak >= 40:
            print("      no matches for 40 days in a row: reached the start of the season")
            break

    # STEP 2: one request per finished match (saved forever after the first time).
    todo, seen = [], set()
    for date, eid, _name in sorted(rows, reverse=True):
        if eid not in seen:
            seen.add(eid)
            todo.append((date, eid))
    net_total = sum(1 for _, eid in todo if not _match_cached(code, eid))
    print(f"\n    STEP 2/3  read each finished match's shots and fouls: {len(todo)} matches, "
          f"{net_total} not saved yet (saved matches are instant)")

    def fetch_match(item):
        net = not _match_cached(code, item[1])
        try:
            return item[0], get_match(code, item[1]), False, net
        except ConnectionError:
            return item[0], None, True, net

    t0, net_done = time.time(), 0
    parsed_list, failed_matches = [], 0
    for i in range(0, len(todo), 20):
        for date, p, bad, net in _parallel(fetch_match, todo[i:i + 20]):
            net_done += 1 if net else 0
            if bad:
                failed_matches += 1
            else:
                parsed_list.append((date, p))
        print(f"      {min(i + 20, len(todo))}/{len(todo)} matches   {_eta(t0, net_done, net_total)}")
    print(f"\n    STEP 3/3  build the league ranges and score the upcoming fixtures")
    names = set()
    for _, p in parsed_list:
        for t in p.get("teams", []):
            names |= set(t["stats"])
    shots_stat, fouls_stat = pick_stat(names, "shots"), pick_stat(names, "fouls")
    matches, incomplete = [], 0
    for date, p in parsed_list:
        rec = match_record(date, p, shots_stat, fouls_stat) if shots_stat and fouls_stat else None
        if rec and start and rec["date"][:10] < start.isoformat():
            continue                       # before this season: not used
        if rec:
            matches.append(rec)
        else:
            incomplete += 1
    return matches, {"failed_days": failed_days, "failed_matches": failed_matches,
                     "incomplete": incomplete, "stats": (shots_stat, fouls_stat)}


def parse_upcoming(data):
    out = []
    for ev in data.get("events", []):
        st = (ev.get("status") or {}).get("type") or {}
        if st.get("completed") or st.get("state") in ("in", "post"):
            continue
        comps = ((ev.get("competitions") or [{}])[0].get("competitors")) or []
        home = next((c for c in comps if c.get("homeAway") == "home"), None)
        away = next((c for c in comps if c.get("homeAway") == "away"), None)
        if not (home and away):
            continue
        hn, an = (home.get("team") or {}).get("displayName"), (away.get("team") or {}).get("displayName")
        if hn and an:
            out.append({"id": str(ev.get("id")), "date": ev.get("date", ""), "home": hn, "away": an})
    return out


def load_upcoming(code):
    today, out, seen = _today(), [], set()
    for k in range(0, DAYS_AHEAD + 1):
        day = today + timedelta(days=k)
        try:
            data = _get(f"{BASE}/{code}/scoreboard?dates={day.strftime('%Y%m%d')}")
        except ConnectionError:
            continue
        for fx in parse_upcoming(data):
            if fx["id"] not in seen:
                seen.add(fx["id"])
                out.append(fx)
    return sorted(out, key=lambda r: r["date"])

# ─────────────────────────────────────────────
# REPORT
# ─────────────────────────────────────────────
# FIRST-HALF FOULS GAP FILLER  (playerstats.football, free, no Firecrawl)
# ─────────────────────────────────────────────

PS = "https://playerstats.football"
PS_LEAGUES = {"eng.1": "premier-league", "ita.1": "serie-a", "esp.1": "la-liga",
              "ger.1": "bundesliga", "fra.1": "ligue-1"}
PS_SEEDS = {"eng.1": "newcastle-united", "ita.1": "napoli", "esp.1": "sevilla", "fra.1": "paris-saint-germain"}
PS_ALIASES = {"internazionale": "inter", "cologne": "koln", "munich": "munchen"}
_PS_NOISE = {"fc", "afc", "cf", "sc", "ac", "as", "ss", "ssc", "cd", "ud", "rc", "rcd", "sv", "vfl", "vfb",
             "tsg", "fsv", "1", "04", "05", "club", "de", "calcio", "and"}


def _tokens(name):
    s = unicodedata.normalize("NFKD", html.unescape(name)).encode("ascii", "ignore").decode().lower()
    return frozenset(PS_ALIASES.get(t, t) for t in re.findall(r"[a-z0-9]+", s) if t not in _PS_NOISE)


def name_score(a, b):
    x, y = _tokens(a), _tokens(b)
    if not x or not y:
        return 0.0
    if x == y:
        return 1.0
    if x <= y or y <= x:
        return 0.9
    return 0.85 * difflib.SequenceMatcher(None, " ".join(sorted(x)), " ".join(sorted(y))).ratio()


def parse_ps_team(page):
    """Team page -> [[date, 'h'/'a', opponent, first-half fouls], ...] from its 'Total' row."""
    soup = BeautifulSoup(page, "html.parser")
    total = soup.find(id="team-total")
    if total is None:
        return []
    fouls = {c["data-fixture"]: c.get("data-no") for c in total.find_all(attrs={"data-fixture": True})}
    opps, dates = {}, {}
    for c in soup.select("div.stat__fixture--team[data-fixture]"):
        img = c.find("img", title=re.compile(r" - (Home|Away)$"))
        if img:
            opps[c["data-fixture"]] = img["title"].rsplit(" - ", 1)[0]
    for c in soup.select("div.stat__fixture--season[data-fixture]"):
        parts = [s.get_text(strip=True) for s in c.find_all("span")]
        try:
            day = datetime.strptime(parts[1] + " 2000", "%d %b %Y")
            years = c.get("data-season", "").split("/")
            year = int(years[0] if day.month >= 7 or len(years) == 1 else years[1])
            dates[c["data-fixture"]] = day.replace(year=year).strftime("%Y-%m-%d")
        except (ValueError, IndexError):
            continue
    venue = {c["data-fixture"]: c.get("data-venue") for c in total.find_all(attrs={"data-fixture": True})}
    return [[dates[f], venue[f], opps[f], float(v)] for f, v in fouls.items()
            if f in dates and f in opps and str(v).isdigit()]


def _ps_get(path):
    req = urllib.request.Request(PS + path, headers={"User-Agent": "Mozilla/5.0"})
    with urllib.request.urlopen(req, timeout=60) as resp:
        page = resp.read().decode("utf-8", "replace")
    time.sleep(1.5)                                  # pages are big; go gently
    return page


def _ps_slugs(page, league):
    return set(re.findall(r'href="(?:%s)?/%s/([a-z0-9\-]+)/fh-fouls"' % (re.escape(PS), league), page)) - {"stats"}


def _ps_find(team, slugs):
    best = max(slugs, key=lambda s: name_score(team, s.replace("-", " ")), default=None)
    return best if best and name_score(team, best.replace("-", " ")) >= 0.6 else None


def ps_value(rows, date, venue, opponent):
    """The page's row for this match: same venue, within a day, same opponent."""
    want = datetime.fromisoformat(date[:10])
    for d, v, opp, n in rows:
        if v == venue and abs((datetime.fromisoformat(d) - want).days) <= 1 and name_score(opp, opponent) >= 0.6:
            return n
    return None


def fill_first_half(code, matches):
    """Fill matches that have no first-half fouls from ESPN. Never overwrites an ESPN value."""
    league = PS_LEAGUES.get(code)
    missing = sorted((m for m in matches if not m.get("fouls1h")), key=lambda m: m["date"], reverse=True)
    if not league or not missing:
        return 0
    print(f"  {len(missing)} matches lack first-half fouls; checking playerstats.football")
    slugs, pages, filled = set(), {}, 0
    os.makedirs(CACHE_DIR, exist_ok=True)

    def team_rows(slug):
        if slug not in pages:
            path = os.path.join(CACHE_DIR, f"ps_{league}_{slug}_{_today():%Y%m%d}.json")
            if os.path.exists(path):
                with open(path, encoding="utf-8") as f:
                    saved = json.load(f)
            else:
                page = _ps_get(f"/{league}/{slug}/fh-fouls")
                saved = {"rows": parse_ps_team(page), "slugs": sorted(_ps_slugs(page, league))}
                with open(path, "w", encoding="utf-8") as f:
                    json.dump(saved, f)
            slugs.update(saved["slugs"])
            pages[slug] = saved["rows"]
        return pages[slug]

    try:
        try:
            slugs.update(_ps_slugs(_ps_get(f"/{league}/stats/fh-fouls"), league))
        except urllib.error.HTTPError as e:
            if e.code != 404:
                raise
        if code in PS_SEEDS:
            team_rows(PS_SEEDS[code])
        for m in missing:
            vals = []
            for team, opp, venue in ((m["home"], m["away"], "h"), (m["away"], m["home"], "a")):
                slug = _ps_find(team, slugs)
                vals.append(ps_value(team_rows(slug), m["date"], venue, opp) if slug else None)
            if None not in vals:
                m["fouls1h"] = tuple(vals)
                filled += 1
    except (urllib.error.URLError, OSError) as e:
        print(f"  playerstats.football stopped answering ({e}); carrying on with what we have")
    print(f"  filled {filled} of {len(missing)}")
    return filled



# ─────────────────────────────────────────────
# SIMILAR-STYLE TEAMS  (info only: never changes or blocks a pick)
# Five cores of three ESPN stats. Each stat: season average -> league thirds (-1 / 0 / +1).
# A core matches when 2 of its 3 stats are in the same band and none is two bands apart.
# Two teams are similar when every core matches.
# ─────────────────────────────────────────────

STYLE_MIN = 5            # matches a team needs before it gets a style
CORES = {
    "control": ("possessionPct", "totalPasses", "passPct"),
    "directness": ("longBallShare", "totalCrosses", "offsides"),
    "attack": ("totalShots", "shotsOnTarget", "wonCorners"),
    "defending": ("effectiveTackles", "interceptions", "effectiveClearance"),
    "discipline": ("foulsCommitted", "yellowCards", "redCards"),
}
CORES_NEEDED = 5         # every core ESPN has data for must match
GROUP_MIN = 10           # group-v-group matches needed before the average is worth reading


def _stat(v):
    return float(str(v).replace("%", "").strip()) if _is_number(v) else None


def season_averages(matches):
    """-> {team: {stat: season average}} for the style stats."""
    seen = {}
    for m in matches:
        for i, side in enumerate(("home", "away")):
            raw = dict((m.get("stats") or ({}, {}))[i])
            lb, passes = _stat(raw.get("totalLongBalls")), _stat(raw.get("totalPasses"))
            if lb is not None and passes:
                raw["longBallShare"] = lb / passes
            for k in (k for core in CORES.values() for k in core):
                x = _stat(raw.get(k))
                if x is not None:
                    seen.setdefault(m[side], {}).setdefault(k, []).append(x)
    avgs = {t: {k: mean(v) for k, v in s.items() if len(v) >= STYLE_MIN} for t, s in seen.items()}
    return {t: s for t, s in avgs.items() if s}


def build_styles(matches):
    """-> (bands {team: {stat: band}}, similar {team: set of teams}, the matches)."""
    avgs = season_averages(matches)
    values = {}
    for s in avgs.values():
        for k, v in s.items():
            values.setdefault(k, []).append(v)
    # a stat must cover most teams and actually differ between them
    ct = {k: cuts(v) for k, v in values.items() if len(v) > len(avgs) / 2}
    bands = {t: {k: disc(v, ct[k]) for k, v in s.items() if k in ct} for t, s in avgs.items()}
    similar = {t: {u for u in bands if u != t and is_similar(bands[t], bands[u])} for t in bands}
    return bands, similar, matches


def matching_cores(a, b):
    """-> (cores that match, cores that differ); cores with under 2 shared stats are left out."""
    same, differ = [], []
    for core, stats in CORES.items():
        gaps = [abs(a[k] - b[k]) for k in stats if k in a and k in b]
        if len(gaps) < 2:
            continue
        (same if gaps.count(0) >= 2 and max(gaps) <= 1 else differ).append(core)
    return same, differ


def is_similar(a, b):
    same, differ = matching_cores(a, b)
    known = len(same) + len(differ)
    return known >= 3 and len(same) >= min(CORES_NEEDED, known)


def style_lines(fx, styles):
    bands, similar, matches = styles
    home, away = fx["home"], fx["away"]
    if home not in bands or away not in bands:
        return ["      STYLE not enough data"]
    out = []
    for tag, team in (("H", home), ("A", away)):
        names = []
        for u in sorted(similar[team]):
            differ = matching_cores(bands[team], bands[u])[1]
            names.append(u + (f" (differs: {', '.join(differ)})" if differ else ""))
        out.append(f"      STYLE {tag} like {team[:20]}: {', '.join(names) or 'no similar team'}")
    hg, ag = similar[home] | {home}, similar[away] | {away}
    games = [m for m in matches if m["home"] in hg and m["away"] in ag]
    parts = []
    for kind in KINDS:
        totals = [sum(m[kind]) for m in games if m.get(kind)]
        if totals:
            parts.append(f"{LABELS[kind].lower()} {mean(totals):.1f} ({len(totals)})")
    note = "" if len(games) >= GROUP_MIN else "  [small sample]"
    out.append(f"      STYLE group v group totals: {', '.join(parts) or 'no matches yet'}{note}")
    return out


def style_coverage(matches):
    bands, similar, _ = build_styles(matches)
    used = sorted({k for b in bands.values() for k in b})
    paired = sum(1 for t in similar if similar[t])
    return (f"  style uses {len(used)} stats: {', '.join(used) or 'none'}\n"
            f"  teams with at least one similar team: {paired} of {len(bands)}")


# ── K-MEANS: every team goes into one of 5 groups (same 15 stats as the rule above) ──

K_GROUPS = 5
STAT_NAMES = {"possessionPct": "possession", "totalPasses": "passes", "passPct": "pass accuracy",
              "longBallShare": "long balls", "totalCrosses": "crosses", "offsides": "offsides",
              "totalShots": "shots", "shotsOnTarget": "shots on target", "wonCorners": "corners",
              "effectiveTackles": "tackles", "interceptions": "interceptions",
              "effectiveClearance": "clearances", "foulsCommitted": "fouls",
              "yellowCards": "yellows", "redCards": "reds"}


def _dist(a, b):
    return sum((x - y) ** 2 for x, y in zip(a, b))


def kmeans(points, k, starts=50, seed=1):
    """points {name: [z-scores]} -> {name: group index}. Best of several starts, repeatable."""
    rng, names, best = random.Random(seed), sorted(points), None
    k = min(k, len(names))
    for _ in range(starts):
        centres = [points[rng.choice(names)]]
        while len(centres) < k:                          # spread the starting points out
            far = [min(_dist(points[n], c) for c in centres) for n in names]
            centres.append(points[rng.choices(names, weights=far if sum(far) else None)[0]])
        labels = None
        for _ in range(100):
            new = {n: min(range(k), key=lambda g: _dist(points[n], centres[g])) for n in names}
            if new == labels:
                break
            labels = new
            for g in range(k):
                members = [points[n] for n in names if labels[n] == g]
                if members:
                    centres[g] = [mean(col) for col in zip(*members)]
        spread = sum(_dist(points[n], centres[labels[n]]) for n in names)
        if best is None or spread < best[0]:
            best = (spread, labels)
    return best[1] if best else {}


def build_kmeans(matches):
    """-> (team -> group number 1..5, group number -> (teams, description), matches)."""
    avgs = season_averages(matches)
    stats = []
    for k in (k for core in CORES.values() for k in core):
        vals = [s[k] for s in avgs.values() if k in s]
        if len(vals) > len(avgs) / 2 and max(vals) > min(vals):
            stats.append((k, mean(vals), pstdev(vals)))
    if not stats:
        return {}, {}, matches
    points = {t: [(s[k] - mu) / sd if k in s else 0.0 for k, mu, sd in stats] for t, s in avgs.items()}
    labels = kmeans(points, K_GROUPS)
    team_group, groups = {}, {}
    for number, g in enumerate(sorted(set(labels.values()),
                                      key=lambda g: min(t for t in labels if labels[t] == g)), 1):
        teams = sorted(t for t in labels if labels[t] == g)
        centre = [mean(col) for col in zip(*(points[t] for t in teams))]
        top = sorted(range(len(stats)), key=lambda i: -abs(centre[i]))[:3]
        about = ", ".join(f"{'high' if centre[i] > 0 else 'low'} {STAT_NAMES[stats[i][0]]}"
                          for i in top if abs(centre[i]) >= 0.5) or "close to league average"
        groups[number] = (teams, about)
        team_group.update({t: number for t in teams})
    return team_group, groups, matches


def kmeans_table(model):
    _, groups, _ = model
    return [f"  K-MEANS group {n} ({about}): {', '.join(teams)}" for n, (teams, about) in groups.items()]


def kmeans_lines(fx, model):
    team_group, groups, matches = model
    home, away = fx["home"], fx["away"]
    if home not in team_group or away not in team_group:
        return ["      K-MEANS not enough data"]
    h, a = team_group[home], team_group[away]
    out = [f"      K-MEANS H {home[:20]}: group {h} ({groups[h][1]})",
           f"      K-MEANS A {away[:20]}: group {a} ({groups[a][1]})"]
    games = [m for m in matches if team_group.get(m["home"]) == h and team_group.get(m["away"]) == a]
    parts = []
    for kind in KINDS:
        totals = [sum(m[kind]) for m in games if m.get(kind)]
        if totals:
            parts.append(f"{LABELS[kind].lower()} {mean(totals):.1f} ({len(totals)})")
    note = "" if len(games) >= GROUP_MIN else "  [small sample]"
    out.append(f"      K-MEANS group {h} v group {a} totals: {', '.join(parts) or 'no matches yet'}{note}")
    return out


# ── HOW EACH TEAM HAS DONE AGAINST THE OPPONENT'S GROUP (both groupings, picked markets only) ──

VS_SMALL = 3             # fewer matches than this against the group is flagged


def _record(matches, team, group, kind):
    """[(venue, made, allowed)] for the team's matches against any team in the group."""
    out = []
    for m in matches:
        v = m.get(kind)
        if not v:
            continue
        if m["home"] == team and m["away"] in group:
            out.append(("H", v[0], v[1]))
        elif m["away"] == team and m["home"] in group:
            out.append(("A", v[1], v[0]))
    return out


def vs_group_lines(fx, rows, ct, lines, styles, model):
    home, away = fx["home"], fx["away"]
    hr, ar = rows.get(home), rows.get(away)
    if not hr or not ar:
        return []
    bands, similar, matches = styles
    team_group, groups, _ = model
    groupings = []                                   # (label, group the HOME team faces, group the AWAY team faces)
    if home in bands and away in bands:
        groupings.append(("STYLE", similar[away] | {away}, similar[home] | {home}))
    if home in team_group and away in team_group:
        groupings.append(("K-MEANS", set(groups[team_group[away]][0]), set(groups[team_group[home]][0])))
    out = []
    for kind in BET_KINDS:
        res = total_check(team_vars(hr, "H", ct, kind), team_vars(ar, "A", ct, kind), kind)
        if not res["pick"]:
            continue
        line = pick_line(lines[kind], res["pick"], res["i"], kind) if lines.get(kind) else None
        for label, faced_h, faced_a in groupings:
            out.append(f"      {label} {LABELS[kind]} v opponent's group"
                       + (f"  (pick {res['pick'].upper()} {line})" if line is not None else ""))
            variables = []
            for team, venue, group in ((home, "H", faced_h), (away, "A", faced_a)):
                games = _record(matches, team, group, kind)
                if not games:
                    out.append(f"        {venue} {team[:20]}: no matches against that group")
                    continue
                here = [g for g in games if g[0] == venue]
                v, text = {}, []
                for key, sample, idx, scope, flip in (("SF", games, 1, "all", False), ("CF", games, 2, "all", True),
                                                      ("Vs", here, 1, venue, False), ("Vc", here, 2, venue, True)):
                    cut = ct[kind]["against" if flip else "for"][scope]
                    if not sample or cut is None:
                        v[key] = 0
                        text.append(f"{key} -")
                        continue
                    avg = mean([g[idx] for g in sample])
                    v[key] = disc(avg, cut, flip=flip)
                    level = disc(avg, cut)
                    text.append(f"{key} {_sg(v[key])} ({avg:.1f} {('low', 'mid', 'high')[level + 1]})")
                variables.append(v)
                hit = ""
                if line is not None:
                    n = sum(1 for _, made, got in games
                            if (made + got > float(line)) == (res["pick"] == "over"))
                    hit = f", pick landed {n}/{len(games)}"
                small = "  [small sample]" if len(games) < VS_SMALL else ""
                out.append(f"        {venue} {team[:20]}: {'  '.join(text)}")
                out.append(f"          {len(games)} games ({len(here)} at this venue){hit}{small}")
            if len(variables) == 2:
                i = intensity(*variables)
                out.append(f"        {label} index {i:g}: {zone(i)}")
    return out



# ─────────────────────────────────────────────
# BACKTEST FUNCTIONS (used by cells 4 and 6)
# ─────────────────────────────────────────────

BACKTEST_KINDS = ("shots", "fouls", "fouls1h")
BACKTEST_SKIP = ("bel.1", "tur.1")      # no ESPN first-half data; left out for now


def _band(v, ln):
    return "H" if v >= ln["mid_top"] else "L" if v <= ln["low_top"] else "M"


def _supports(pick, a, b):
    """Over: both HIGH, or one HIGH and one MID. Under: both LOW, or one LOW and one MID."""
    want = "H" if pick == "over" else "L"
    return want in (a, b) and {a, b} <= {want, "M"}


# ─────────────────────────────────────────────
# REFEREE: the LAST filter. ESPN names the referee in each match summary. His average fouls (only matches played
# BEFORE the game) is placed on the league's LOW / MID / HIGH range for that market. OVER wants HIGH, UNDER wants LOW.
# ─────────────────────────────────────────────

REF_MIN_GAMES = 3          # matches the referee needs before the game for his average to count
REF_MID_PASSES = True      # True: a supporting OR a MID (neutral) referee passes; only one who contradicts the pick vetoes it
REF_NA_PASSES = False      # False: no referee named / too few matches = the filter does not confirm the pick
REF_VIEWS = (("supports", "referee SUPPORTS"), ("neutral", "referee MID (neutral)"),
             ("contradicts", "referee CONTRADICTS"), (None, "no referee data"))
_BAND_NAME = {"L": "LOW", "M": "MID", "H": "HIGH"}


def parse_referee(js):
    """Main referee's name from an ESPN summary (gameInfo.officials). None when ESPN does not name one."""
    pools = [(js.get("gameInfo") or {}).get("officials") or []]
    for comp in (js.get("header") or {}).get("competitions") or []:
        pools.append(comp.get("officials") or [])
    for pool in pools:
        refs = []
        for o in pool:
            pos = o.get("position") or {}
            role = f"{pos.get('name') or ''} {pos.get('displayName') or ''}".lower().strip()
            name = (o.get("fullName") or o.get("displayName") or "").strip()
            if name:
                refs.append((role, name, o.get("order")))
        main = [r for r in refs if "referee" in r[0]
                and not any(w in r[0] for w in ("assistant", "fourth", "4th", "video", "var"))]
        if main:
            return main[0][1]
        unlabeled = [r for r in refs if not r[0] and r[2] == 1]      # no roles given: the first-listed official
        if unlabeled:
            return unlabeled[0][1]
    return None


def referee_range(ln, band=None):
    """The league's LOW | MID | HIGH match-total range, with the band the referee fell in marked >> <<."""
    parts = (("L", f"LOW {ln['min']:.0f}-{ln['low_top']:.1f}"), ("M", f"MID {ln['low_top']:.1f}-{ln['mid_top']:.1f}"),
             ("H", f"HIGH {ln['mid_top']:.1f}-{ln['max']:.0f}"))
    return " | ".join(f">> {t} <<" if b == band else t for b, t in parts)


def referee_check(ref, prior, kind, ln, pick):
    """The referee's average total (from `prior` only) on the league's range for this market.
    -> {'band','view' (supports/neutral/contradicts/None),'ok' (True/False/None),'short','text'}"""
    label = LABELS[kind]
    out = {"ref": ref, "avg": None, "n": 0, "band": None, "view": None, "ok": None, "short": "REF n/a"}
    if not ref:
        out["text"] = f"REFEREE {label}: not named by ESPN"
        return out
    totals = [sum(m[kind]) for m in prior if m.get("ref") == ref and m.get(kind)]
    out["n"] = len(totals)
    if len(totals) < REF_MIN_GAMES:
        out["text"] = f"REFEREE {ref}: only {len(totals)} {label} matches so far (needs {REF_MIN_GAMES}), no average"
        out["short"] = f"REF {ref[:18]} n/a ({len(totals)} matches)"
        return out
    avg = mean(totals)
    band = _band(avg, ln)
    want = "H" if pick == "over" else "L"
    view = "supports" if band == want else "neutral" if band == "M" else "contradicts"
    out.update(avg=avg, band=band, view=view, ok=view == "supports" or (REF_MID_PASSES and view == "neutral"))
    out["text"] = (f"REFEREE {ref}: {avg:.1f} {label} per match over {len(totals)} matches -> {_BAND_NAME[band]} "
                   f"({'neutral for' if view == 'neutral' else view.upper()} the {pick})\n        {referee_range(ln, band)}")
    out["short"] = f"REF {ref[:18]} {avg:.1f} {_BAND_NAME[band]} {view}"
    return out


def ref_pass(p):
    """True when a pick gets through the referee filter."""
    ok = p.get("ref_ok")
    return ok is True or (ok is None and REF_NA_PASSES)


def ref_coverage(matches):
    named = [m for m in matches if m.get("ref")]
    text = f"  referee named by ESPN in {len(named)} of {len(matches)} matches ({len({m['ref'] for m in named})} different referees)"
    return text + ("   <- none named: ESPN may not publish officials for this league" if matches and not named else "")


def referee_lines(code, fx, rows, ct, lines, matches):
    """Live run: the final filter for a fixture that already has a fouls pick (needs the referee to be announced)."""
    try:
        ref = parse_referee(_get(f"{BASE}/{code}/summary?event={fx['id']}"))
    except ConnectionError:
        ref = None
    hr, ar = rows.get(fx["home"]), rows.get(fx["away"])
    out = []
    for kind in BACKTEST_KINDS:
        res = total_check(team_vars(hr, "H", ct, kind), team_vars(ar, "A", ct, kind), kind)
        if not res["pick"] or not lines.get(kind):
            continue
        rc = referee_check(ref, matches, kind, lines[kind], res["pick"])
        verdict = {True: "PASSES", False: "FAILS (veto)", None: "NOT CONFIRMED"}[rc["ok"]]
        verdict += "  (optional: a veto only if you choose to use it)"
        out.append(f"      {rc['text']}")
        out.append(f"        referee filter (last): {LABELS[kind]} {res['pick'].upper()} {verdict}")
    if not ref:
        out.append("      referee not announced yet (ESPN names him closer to kick-off): run again later to check him")
    return out


PASS_MIN_GAMES = 5


def pass_lines(fx, prior, bands):
    """Each team's passing band and average, shown under a qualified pick."""
    seen = {}
    for m in prior:
        for i, side in enumerate(("home", "away")):
            x = _stat(((m.get("stats") or ({}, {}))[i]).get("totalPasses"))
            if x is not None:
                seen.setdefault(m[side], []).append(x)
    names = {-1: "LOW", 0: "MID", 1: "HIGH"}
    out = []
    for tag, team in (("H", fx["home"]), ("A", fx["away"])):
        if team in bands and seen.get(team):
            out.append(f"      PASS GROUP {tag} {team[:22]}: {names[bands[team]]} ({mean(seen[team]):.0f} passes per match)")
        else:
            out.append(f"      PASS GROUP {tag} {team[:22]}: no passing data")
    return out


def pass_bands(prior):
    """{team: -1 low / 0 mid / +1 high}: each team's average total passes per match, in league thirds (prior matches only)."""
    seen = {}
    for m in prior:
        for i, side in enumerate(("home", "away")):
            x = _stat(((m.get("stats") or ({}, {}))[i]).get("totalPasses"))
            if x is not None:
                seen.setdefault(m[side], []).append(x)
    avgs = {t: mean(v) for t, v in seen.items() if len(v) >= PASS_MIN_GAMES}
    if len(avgs) < 6:
        return {}
    ct = cuts(list(avgs.values()))
    return {t: disc(v, ct) for t, v in avgs.items()}


def shot_bands(prior):
    """{team: -1 low / 0 mid / +1 high}: each team's average shots per match in league thirds (prior matches only)."""
    seen = {}
    for m in prior:
        if m.get("shots"):
            seen.setdefault(m["home"], []).append(m["shots"][0])
            seen.setdefault(m["away"], []).append(m["shots"][1])
    avgs = {t: mean(v) for t, v in seen.items() if len(v) >= PASS_MIN_GAMES}
    if len(avgs) < 6:
        return {}
    ct = cuts(list(avgs.values()))
    return {t: disc(v, ct) for t, v in avgs.items()}


def pass_group_ok(pick, bands, home, away):
    """Over: neither team in the HIGH passing band. Under: neither team in the LOW band. None if a team is unknown."""
    if home not in bands or away not in bands:
        return None
    bad = 1 if pick == "over" else -1
    return bands[home] != bad and bands[away] != bad


def backtest_match(game, prior):
    """Index picks for one finished match, checked against each team's totals v the other's k-means group."""
    day = game["date"][:10]
    rows, lines = build_rows(prior), match_lines(prior)
    ct = league_cuts(rows)
    team_group, groups, _ = build_kmeans(prior)
    bands = pass_bands(prior)
    sbands = shot_bands(prior)
    home, away = game["home"], game["away"]
    if home not in rows or away not in rows or min(len(rows[home]), len(rows[away])) < MIN_TEAM_GAMES:
        return []
    found = []
    for kind in BACKTEST_KINDS:
        ln = lines.get(kind)
        hv, av_ = team_vars(rows[home], "H", ct, kind), team_vars(rows[away], "A", ct, kind)
        res = total_check(hv, av_, kind)
        if res["zone"] not in ("over", "under") or not ln or not game.get(kind):
            continue
        pick, actual = res["zone"], sum(game[kind])
        blocked = None                      # which rule would have thrown this pick out
        if not res["pick"]:
            form, venue = not form_ok(hv, av_, pick), not venue_ok(hv, av_, pick)   # 1H is only blocked when both
            blocked = "form and venue" if form and venue else "form only" if form else "venue only"
        line, strong = pick_line(ln, pick, res["i"], kind), is_strong(pick, res["i"], kind)
        before = [sum(m[kind]) for m in prior if m.get(kind)]
        chance = sum(t > line if pick == "over" else t < line for t in before) / len(before)
        old_line = ln[pick]
        chance_old = sum(t > old_line if pick == "over" else t < old_line for t in before) / len(before)
        played = min(sum(1 for m in prior if team in (m["home"], m["away"])) for team in (home, away))
        r = {"played": played, "chance_old": chance_old, "blocked": blocked, "strong": strong, "won_old": actual > ln["over"] if pick == "over" else actual < ln["under"],
             "chance": chance, "day": day, "home": home, "away": away, "kind": kind, "pick": pick, "line": line, "actual": actual,
             "won": actual > line if pick == "over" else actual < line, "both": None, "combined": None,
             "detail": "not enough games against a group"}
        if home in team_group and away in team_group:
            sides = []
            for team, opp in ((home, away), (away, home)):
                games = _record(prior, team, set(groups[team_group[opp]][0]), kind)
                if games:
                    totals = [made + got for _, made, got in games]
                    n = sum(1 for t in totals if (t > line if pick == "over" else t < line))
                    sides.append((mean(totals), _band(mean(totals), ln), n, len(totals), team))
            if len(sides) == 2:
                (av, ab, *_), (bv, bb, *_) = sides
                mid = (av + bv) / 2
                r["both"] = _supports(pick, ab, bb)
                r["combined"] = _band(mid, ln) == ("H" if pick == "over" else "L")
                r["detail"] = "; ".join(f"{t[:18]} {v:.1f} {band} ({n}/{size} {pick})"
                                        for v, band, n, size, t in sides) + f"; average {mid:.1f} {_band(mid, ln)}"
        # first-half picks: also try supporting them with the FULL-MATCH totals v the opponent's group
        full_ln = lines.get("fouls")
        if kind == "fouls1h" and full_ln and home in team_group and away in team_group:
            avgs = []
            for team, opp in ((home, away), (away, home)):
                games = _record(prior, team, set(groups[team_group[opp]][0]), "fouls")
                if games:
                    avgs.append(mean([made + got for _, made, got in games]))
            if len(avgs) == 2:
                r["full_band"] = _supports(pick, *[_band(v, full_ln) for v in avgs])
                r["full_half"] = _supports(pick, *[_band(v / 2, ln) for v in avgs])
                r["detail"] += f"\n      full match v group: {avgs[0]:.1f} and {avgs[1]:.1f}; halved {avgs[0] / 2:.1f} and {avgs[1] / 2:.1f}"
        r["pass_ok"] = pass_group_ok(pick, bands, home, away)
        r["pb"] = (bands[home], bands[away]) if home in bands and away in bands else None
        r["sb"] = (sbands[home], sbands[away]) if home in sbands and away in sbands else None
        rc = (referee_check(game.get("ref"), prior, kind, ln, pick) if kind != "shots"       # no referee check for shots
              else {"view": None, "ok": None, "short": "", "text": "REFEREE: not used for shots"})
        r.update(ref_view=rc["view"], ref_ok=rc["ok"], ref_short=rc["short"])
        r["detail"] += "\n      " + rc["text"]
        found.append(r)
    return found


def _rate(picks):
    won = sum(p["won"] for p in picks)
    return f"{won}/{len(picks)} won ({100 * won / len(picks):.0f}%)" if picks else "no picks"


def backtest_summary(picks):
    out = []
    for kind in list(KINDS) + [None]:
        sel = [p for p in picks if kind is None or p["kind"] == kind]
        if not sel:
            continue
        out.append(f"\n  {LABELS[kind] if kind else 'ALL MARKETS'}")
        out.append(f"    index picks on their own:          {_rate(sel)}")
        out.append(f"    any match would hit these lines:   {100 * sum(p['chance'] for p in sel) / len(sel):.0f}%")
        for flag, label in ((True, "STRONG picks (further line)"), (False, "normal picks")):
            part = [p for p in sel if p["strong"] is flag]
            out.append(f"    {label + ':':<35}{_rate(part)}")
            if flag and part:
                out.append(f"    {'  any match would hit:':<35}{100 * sum(p['chance'] for p in part) / len(part):.0f}%")
                out.append(f"    {'  same picks at the old line:':<35}{sum(p['won_old'] for p in part)}/{len(part)} won")
        for key, label in (("both", "group SUPPORTS (your rule)"), ("combined", "group average supports")):
            out.append(f"    {label + ':':<35}{_rate([p for p in sel if p[key] is True])}")
            out.append(f"    {'  does not support:':<35}{_rate([p for p in sel if p[key] is False])}")
        if kind != "shots":
            for view, label in REF_VIEWS:
                out.append(f"    {label + ':':<35}{_rate([p for p in sel if p.get('ref_view') == view])}")
            out.append(f"    {'referee passes (last filter):':<35}{_rate([p for p in sel if ref_pass(p)])}")
            out.append(f"    {'  group supports + referee passes:':<35}{_rate([p for p in sel if p['both'] is True and ref_pass(p)])}")
        if kind == "fouls1h":
            for key, label in (("full_band", "FULL-MATCH range supports"), ("full_half", "FULL-MATCH halved supports")):
                out.append(f"    {label + ':':<35}{_rate([p for p in sel if p.get(key) is True])}")
                out.append(f"    {'  does not support:':<35}{_rate([p for p in sel if p.get(key) is False])}")
    return out


def blocked_summary(picks):
    """Does the contradiction rule help? Allowed picks against the ones it threw out."""
    out = ["\n===== CONTRADICTION RULE: allowed v blocked ====="]
    for kind in BACKTEST_KINDS:
        sel = [p for p in picks if p["kind"] == kind]
        if not sel:
            continue
        out.append(f"\n  {LABELS[kind]}{'':<22}rule line            old line")
        for label, want in (("allowed", None), ("blocked: form only", "form only"),
                            ("blocked: venue only", "venue only"), ("blocked: form and venue", "form and venue")):
            part = [p for p in sel if p["blocked"] == want]
            if not part:
                out.append(f"    {label + ':':<28}no picks")
                continue
            old = sum(p["won_old"] for p in part)
            out.append(f"    {label + ':':<28}{_rate(part):<21}{old}/{len(part)} ({100 * old / len(part):.0f}%)"
                       f"   any match {100 * sum(p['chance'] for p in part) / len(part):.0f}%")
    return out





# ─────────────────────────────────────────────
# PAST-SEASON LOADER (used by cells 6 and 7)
# ─────────────────────────────────────────────

def load_season(code, start, end):
    """Every finished match between two dates (shots, fouls, first-half fouls, stats), no gap filler."""
    days = [start + timedelta(days=k) for k in range((end - start).days + 1)]
    fmt = lambda d: d.strftime("%Y%m%d")

    def fetch_day(d):
        try:
            return _cached_rows(code, f"day_{fmt(d)}", True,
                                lambda: _event_rows(_get(f"{BASE}/{code}/scoreboard?dates={fmt(d)}")))
        except ConnectionError:
            return []

    rows, t0 = [], time.time()
    for i in range(0, len(days), 30):
        for r in _parallel(fetch_day, days[i:i + 30]):
            rows += r
        print(f"      days {min(i + 30, len(days))}/{len(days)}, {len(rows)} matches found   "
              f"{_eta(t0, min(i + 30, len(days)), len(days), 'up to ')}")
    todo, seen = [], set()
    for d, eid, _ in sorted(rows, reverse=True):
        if eid not in seen:
            seen.add(eid)
            todo.append((d, eid))
    print(f"    reading {len(todo)} matches ({sum(1 for _, e in todo if not _match_cached(code, e))} not saved yet)")

    def fetch_match(item):
        try:
            p = get_match(code, item[1])
            p["_eid"] = item[1]
            return item[0], p
        except ConnectionError:
            return item[0], None

    parsed, t0 = [], time.time()
    for i in range(0, len(todo), 20):
        parsed += [x for x in _parallel(fetch_match, todo[i:i + 20]) if x[1]]
        print(f"      {min(i + 20, len(todo))}/{len(todo)} matches   {_eta(t0, min(i + 20, len(todo)), len(todo))}")
    # saved matches with no player rows (ESPN had no rosters when they were saved): scrape them again ONCE, but only for competitions
    # where ESPN does publish rosters (30%+ of the matches have them). Marked 'retried' so a competition without rosters is never retried.
    gaps = [p for _, p in parsed if not p.get("players") and not p.get("retried")]
    if parsed and gaps and 1 - len(gaps) / len(parsed) >= 0.3:
        print(f"    {len(gaps)} saved matches have no player rows; scraping them again once")

        def again(p):
            eid = p["_eid"]
            try:
                fresh = parse_summary(_get(f"{BASE}/{code}/summary?event={eid}"))
            except ConnectionError:
                return
            if not fresh["teams"]:
                return
            fresh["retried"] = True
            with open(os.path.join(CACHE_DIR, f"{code}_{eid}.json"), "w", encoding="utf-8") as f:
                json.dump(fresh, f, ensure_ascii=False)
            p.clear()
            p.update(fresh)
            p["_eid"] = eid
        for i in range(0, len(gaps), 20):
            _parallel(again, gaps[i:i + 20])
            print(f"      {min(i + 20, len(gaps))}/{len(gaps)} matches again")
    names = set()
    for _, p in parsed:
        for t in p.get("teams", []):
            names |= set(t["stats"])
    shots_stat, fouls_stat = pick_stat(names, "shots"), pick_stat(names, "fouls")
    out = [match_record(d, p, shots_stat, fouls_stat) for d, p in parsed] if shots_stat and fouls_stat else []
    return sorted([m for m in out if m], key=lambda m: m["date"], reverse=True)




# ─────────────────────────────────────────────
# SINGLE-TEAM HELPERS AND GROUPINGS (used by cells 9 and 10)
# ─────────────────────────────────────────────

def _avoid(p, which):
    """True when neither team is in the band that should be avoided."""
    over = p["pick"] == "over"
    if which == "passes, same as fouls":      # over: neither HIGH passes, under: neither LOW
        pb, bad = p.get("pb"), (1 if over else -1)
    elif which == "passes, reversed":         # over: neither LOW passes, under: neither HIGH
        pb, bad = p.get("pb"), (-1 if over else 1)
    else:                                     # shots bands: over: neither LOW shots, under: neither HIGH
        pb, bad = p.get("sb"), (-1 if over else 1)
    return None if pb is None else (pb[0] != bad and pb[1] != bad)


GROUPINGS = ("passes, same as fouls", "passes, reversed", "shots bands, aligned")


# ---------- B) single team ----------

def team_lines(prior, kind):
    vals = [v for m in prior if m.get(kind) for v in m[kind]]
    if len(vals) < 40:
        return None
    lo, hi = cuts(vals)
    return {"over": half_down(lo), "under": half_up(hi), "low_top": lo, "mid_top": hi}


def team_index(own, opp):
    """Team A's attack (SF, Vs) against team B's defence (CF, Vc). Doubled so the 70 / 130 limits mean the same as for totals."""
    return I_BASE + 2 * (W_SF * own["SF"] + W_VS * own["Vs"] - W_CF * opp["CF"] - W_VC * opp["Vc"])


def team_blocked(own, opp, z):
    if z == "over":
        return own["SF"] < 0 or own["Vs"] < 0 or opp["CF"] > 0 or opp["Vc"] > 0
    return own["SF"] > 0 or own["Vs"] > 0 or opp["CF"] < 0 or opp["Vc"] < 0


TEAM_DISTANCES = (30, 50, 70, 90)        # over at 100 + d or more, under at 100 - d or less (30 is what totals use)
MIN_TEAM_PICKS_TO_CHOOSE = 100


def team_total_picks(game, prior, kind="shots"):
    """Every team-match with its index, both lines and the block flags; the limits are applied later."""
    rows = build_rows(prior)
    home, away = game["home"], game["away"]
    if home not in rows or away not in rows or min(len(rows[home]), len(rows[away])) < MIN_TEAM_GAMES or not game.get(kind):
        return []
    ct, ln = league_cuts(rows), team_lines(prior, kind)
    hv, av = team_vars(rows[home], "H", ct, kind), team_vars(rows[away], "A", ct, kind)
    if hv is None or av is None or ln is None:
        return []
    before = [v for m in prior if m.get(kind) for v in m[kind]]
    bands = pass_bands(prior)
    pb = (bands[home], bands[away]) if home in bands and away in bands else None
    out = []
    for team, own, opp, actual in ((home, hv, av, game[kind][0]), (away, av, hv, game[kind][1])):
        r = {"team": team, "pb": pb, "sb": None, "i": team_index(own, opp), "actual": actual, "day": game["date"][:10]}
        for side in ("over", "under"):
            line = ln[side]
            r[side] = {"line": line, "won_old": actual > line if side == "over" else actual < line,
                       "chance_old": sum(v > line if side == "over" else v < line for v in before) / len(before),
                       "blocked": team_blocked(own, opp, side)}
        out.append(r)
    return out


def team_selection(cands, d, blocked_ok=False):
    """Apply the limits 100 - d / 100 + d to the candidates -> list of picks."""
    picks = []
    for r in cands:
        side = "over" if r["i"] >= 100 + d else "under" if r["i"] <= 100 - d else None
        if side and (blocked_ok or not r[side]["blocked"]):
            picks.append(dict(r[side], pick=side, pb=r["pb"], sb=r["sb"]))
    return picks




# ─────────────────────────────────────────────

def _sg(v):
    return f"{v:+d}" if v else " 0"


def _fmt(v):
    return "n/a" if v is None else f"{v:.1f}"


def print_league(code, matches, gaps, lines, ct):
    print(f"\n  === {code}: {len(matches)} finished matches with shots and fouls ===")
    if gaps["incomplete"] or gaps["failed_matches"] or gaps["failed_days"]:
        print(f"  gaps: {gaps['incomplete']} matches missing shots or fouls, "
              f"{gaps['failed_matches']} match requests failed, {gaps['failed_days']} days failed "
              f"(rerun fills network gaps)")
    print(f"  first-half fouls available in {sum(1 for m in matches if m.get('fouls1h'))} of {len(matches)} matches")
    print(ref_coverage(matches))
    why = {}
    for m in matches:
        if not m.get("fouls1h"):
            why[m.get("fh_why") or "unknown"] = why.get(m.get("fh_why") or "unknown", 0) + 1
    for reason, n in sorted(why.items(), key=lambda x: -x[1]):
        print(f"      missing {n}: {reason}")
    for kind in KINDS:
        ln = lines.get(kind)
        if ln:
            print(f"  {LABELS[kind]:<8} match totals: low third up to {ln['low_top']:.1f}, "
                  f"middle third up to {ln['mid_top']:.1f}   ->   OVER {ln['over']}  /  UNDER {ln['under']}")
        else:
            print(f"  {LABELS[kind]:<8} not enough matches yet for lines")


def group_support(fx, kind, pick, lines, km):
    """True / False / None (no group data): each team's match totals v the opponent's k-means group fit the pick."""
    team_group, groups, matches = km
    ln = lines.get(kind)
    if not ln or fx["home"] not in team_group or fx["away"] not in team_group:
        return None
    bands = []
    for team, opp in ((fx["home"], fx["away"]), (fx["away"], fx["home"])):
        games = _record(matches, team, set(groups[team_group[opp]][0]), kind)
        if not games:
            return None
        bands.append(_band(mean([made + got for _, made, got in games]), ln))
    return _supports(pick, *bands)


def fixture_report(fx, rows, ct, lines, gate=None):
    """-> (text lines, qualifies). qualifies is True when a market you bet gives a pick that passes its rules."""
    out = [f"\n  {fx['date'][:10]} {fx['date'][11:16]}   {fx['home']} v {fx['away']}"]
    hr, ar = rows.get(fx["home"]), rows.get(fx["away"])
    if not hr or not ar:
        out.append("    no history for one of the teams")
        return out, False
    if min(len(hr), len(ar)) < MIN_TEAM_GAMES:
        out.append(f"    too early: a team has played fewer than {MIN_TEAM_GAMES} league matches")
        return out, False
    qualifies = False
    for kind in KINDS:
        h = team_vars(hr, "H", ct, kind)
        a = team_vars(ar, "A", ct, kind)
        res = total_check(h, a, kind)
        ln = lines.get(kind)
        if res["pick"] and ln:
            head = (f"PICK {res['pick'].upper()} {pick_line(ln, res['pick'], res['i'], kind)}"
                    + ("  [STRONG]" if is_strong(res["pick"], res["i"], kind) else ""))
        elif res["pick"]:
            head = f"PICK {res['pick'].upper()} (no line yet)"
        else:
            head = "no pick"
        if res["pick"] and kind not in BET_KINDS:
            head += "  (watch only)"
        elif res["pick"] and kind in SUPPORT_REQUIRED:
            sup = gate(kind, res["pick"]) if gate else None
            if sup:
                head += "  QUALIFIED (pass group ok)"
                qualifies = True
            else:
                head += "  NOT QUALIFIED (" + ("no passing data" if sup is None else "a team is in the wrong passing band") + ")"
        elif res["pick"]:
            head += "  QUALIFIED"
            qualifies = True
        rng = lines.get(kind)
        if rng:
            out.append(f"    {LABELS[kind]:<8} league totals: LOW {rng['min']:.0f} to {rng['low_top']:.1f}"
                       f"  |  MID {rng['low_top']:.1f} to {rng['mid_top']:.1f}"
                       f"  |  HIGH {rng['mid_top']:.1f} to {rng['max']:.0f}")
        out.append(f"    {LABELS[kind]:<8} I {res['i']}   {res['zone']} zone   {head}"
                   + (f"   [{res['note']}]" if res["note"] and not res["pick"] else ""))
        for name, v, side in ((fx["home"], h, "H"), (fx["away"], a, "A")):
            if v is None:
                out.append(f"      {side} {name[:22]:<23}no index")
                continue
            out.append(f"      {side} {name[:22]:<23}SF {_sg(v['SF'])}  Vs {_sg(v['Vs'])}  CF {_sg(v['CF'])}  Vc {_sg(v['Vc'])}"
                       f"   last5 {_fmt(v['form_for'])}/{_fmt(v['form_against'])}"
                       f"   venue {_fmt(v['venue_for'])}/{_fmt(v['venue_against'])} ({v['n_venue']} games)")
    return out, qualifies


def print_fixture(fx, rows, ct, lines, gate=None):
    out, qualifies = fixture_report(fx, rows, ct, lines, gate)
    print("\n".join(out))
    return out, qualifies


def reports_folder():
    """ari_ut_shots_fouls_reports folder next to this file, same place as espn_cache."""
    folder = os.path.join(HERE, REPORTS_DIR)
    os.makedirs(folder, exist_ok=True)
    return folder


def picks_path():
    """ari_ut_shots_fouls_reports/ari_ut_shots_fouls_picks_<date>.txt next to this file;
    _2, _3 ... if one already exists today."""
    folder = reports_folder()
    base = os.path.join(folder, f"ari_ut_shots_fouls_picks_{_today().isoformat()}")
    path, n = base + ".txt", 2
    while os.path.exists(path):
        path, n = f"{base}_{n}.txt", n + 1
    return path


def save_picks(sections):
    """sections: [(league code, header lines, [fixture line blocks])]. Only qualifying fixtures are written."""
    total = sum(len(b) for _, _, b in sections)
    out = [f"ARI-UT SHOTS + FOULS - qualifying forecasts only   ({_today().isoformat()})",
           f"{total} qualifying fixtures in {len(sections)} leagues",
           "Variables per team (-1, 0 or +1): SF = shots/fouls (1H: first-half fouls) it makes, last 5 | CF = shots/fouls it concedes, last 5",
           "  Vs = makes, home or away venue only | Vc = concedes, home or away venue only | last5 and venue = for/against averages",
           "Referee: last filter, his average fouls on the league's LOW / MID / HIGH range (if ESPN has announced him). Player unavailability: check by hand."]
    for code, head, blocks in sections:
        if not blocks:
            continue
        out.append(f"\n=== {code} ===")
        out += head
        for b in blocks:
            out += b
    path = picks_path()
    with open(path, "w", encoding="utf-8") as f:
        f.write("\n".join(out) + "\n")
    return path, total


def run_all():
    print("  ARI-UT SHOTS + FOULS   (match totals, Goal Intensity formula, no xG gate)")
    sections = []
    if SAVE_PICKS:
        print(f"  Qualifying forecasts will be saved in: {reports_folder()}")
    try:
        _run_leagues(sections)
    finally:
        if SAVE_PICKS:
            path, total = save_picks(sections)
            print(f"\n  SAVED {total} qualifying forecasts to:\n  {path}")
    print("\n  Done. Referee is checked when ESPN has named him (re-run closer to kick-off if not). Player unavailability: check by hand.")


def _run_leagues(sections):
    for lg in RUN_LEAGUES:
        code = resolve_code(lg)
        use_league_rules(code)
        try:
            print(f"\n  {code}: loading history (saved days and matches are instant; only new ones are fetched)")
            matches, gaps = load_matches(code)
            if len(matches) < 30:
                print(f"  only {len(matches)} usable matches for {code}; too few for cut-offs")
                continue
            fill_first_half(code, matches)
            rows = build_rows(matches)
            ct = league_cuts(rows)
            lines = match_lines(matches)
            print_league(code, matches, gaps, lines, ct)
            bands = pass_bands(matches)
            print(f"  pass group built for {len(bands)} teams (k-means groups are no longer used in the live run)")
            fixtures = load_upcoming(code)
            if not fixtures:
                print(f"\n  no upcoming fixtures in the next {DAYS_AHEAD} days")
            head = [f"  {len(matches)} finished matches with shots and fouls"]
            for kind in KINDS:
                ln = lines.get(kind)
                if ln:
                    head.append(f"  {LABELS[kind]} lines: OVER {ln['over']} / UNDER {ln['under']}")
            blocks = []
            for fx in fixtures:
                out, qualifies = print_fixture(fx, rows, ct, lines,
                                               lambda kind, pick, fx=fx: pass_group_ok(pick, bands, fx["home"], fx["away"]))
                if qualifies:
                    style = pass_lines(fx, matches, bands) + referee_lines(code, fx, rows, ct, lines, matches)
                    print("\n".join(style))
                    out += style
                    blocks.append(out)
            sections.append((code, head, blocks))
        except (ValueError, ConnectionError) as e:
            print(f"\n  Could not finish {code}: {e}")



# ─────────────────────────────────────────────
# FATIGUE + PLAYER UNAVAILABILITY (new)
#
# FATIGUE: rest = days between the team's previous finished match in ANY competition (league, cups, Europe) and this kick-off.
#   The schedule is built in cell 3 from ESPN's scoreboards of the league and its supporting competitions.
#   Under REST_BAD_DAYS (3) days of rest = a bad sign.
#
# PLAYER UNAVAILABILITY, from the real starting XI (public about 1h before kick-off, so a LAST filter):
#   usual XI  = the 11 players who started most often in the team's last LINEUP_FORM matches that have a lineup.
#   missing   = a usual starter who is not in today's starting XI.
#   For each missing DEFENDER: his defensive contribution per game (tackles + interceptions + clearances + blocks, season so far)
#   is compared with the next-best AVAILABLE player of the same position (in today's matchday squad, not a usual starter).
#   Centre-backs are compared with the next TWO. If he is DEF_RATIO (1.4 = 40%) or more above one or both, that is a bad sign.
# ─────────────────────────────────────────────

REST_BAD_DAYS = 3.0     # less than this many days between matches = tired
LINEUP_FORM = 10        # usual XI looks at the team's last 10 matches that have a lineup
LINEUP_MIN = 5          # and needs at least this many lineups, or the team gets no verdict
DEF_RATIO = 1.4         # missing player at least 40% above the backup = bad
DEF_MIN_APPS = 3        # a player needs this many appearances with stats this season to be compared
DEF_CLASSES = ("CB", "FB", "D", "DM")     # positions where the defensive comparison is made
TWO_BACKUPS = ("CB", "D")                 # compared with the next two (a generic "D" cannot tell CB from full-back, so it gets two too)
# defensive contribution = the first stat found in each group, added up (ESPN names vary by league; run probe_roster to see what yours has)
DEF_GROUPS = (("effectiveTackles", "totalTackles", "tacklesWon", "tackles"),
              ("interceptions",),
              ("effectiveClearance", "totalClearance", "clearances", "totalClearances"),
              ("blockedShots", "shotsBlocked", "blocks"))


def def_value(stats):
    """One player's defensive contribution in one match, or None if ESPN gave none of the stats."""
    total, found = 0.0, False
    for group in DEF_GROUPS:
        for k in group:
            v = _stat((stats or {}).get(k))
            if v is not None:
                total += v
                found = True
                break
    return total if found else None


def pos_class(pos):
    """ESPN position label -> CB / FB / DM / D (generic defender) / GK / M / F / None (unknown, e.g. SUB)."""
    p = (pos or "").upper().replace(" ", "")
    if not p or p in ("SUB", "S"):
        return None
    if p in ("G", "GK"):
        return "GK"
    if p.startswith("CD") or p.startswith("CB") or p == "SW":
        return "CB"
    if p in ("LB", "RB", "LWB", "RWB", "WB", "LB-L", "RB-R") or p.endswith("WB"):
        return "FB"
    if p in ("DM", "CDM", "CM-D", "DMF"):
        return "DM"
    if p == "D":
        return "D"
    if p.startswith(("CM", "AM", "LM", "RM", "M")):
        return "M"
    if p.startswith(("F", "ST", "CF", "LW", "RW", "SS")):
        return "F"
    return None


def roster_rows(parsed):
    """{team: [compact player rows]} from the cached roster rows (no new download needed)."""
    out = {}
    for p in parsed.get("players") or []:
        if p.get("name"):
            out.setdefault(p.get("team"), []).append({"n": p["name"], "p": p.get("pos"), "s": bool(p.get("starter")),
                                                      "in": bool(p.get("subbedIn")), "d": def_value(p.get("stats"))})
    return out


def roster_for(ros, team):
    """The team's roster rows, allowing for a differently written team name."""
    if team in ros:
        return ros[team]
    best = max(ros, key=lambda n: name_score(n, team), default=None)
    return ros[best] if best and name_score(best, team) >= 0.6 else None


def xi_names(rows):
    """Names of the starters, only if exactly eleven are listed (otherwise the lineup is treated as not published)."""
    xi = [r["n"] for r in rows or [] if r["s"]]
    return xi if len(xi) == 11 else None


def _dt(s):
    try:
        return datetime.strptime(str(s)[:16], "%Y-%m-%dT%H:%M")
    except ValueError:
        return datetime.strptime(str(s)[:10], "%Y-%m-%d")


def rest_info(team, when, sched):
    """Days (one decimal) since the team's previous finished match in any loaded competition. None if there is none.
    `sched` = {team: sorted list of kick-off datetimes}."""
    lst = sched.get(team)
    if not lst:
        return None
    from bisect import bisect_left
    w = _dt(when)
    k = bisect_left(lst, w)
    return None if k == 0 else round((w - lst[k - 1]).total_seconds() / 86400, 1)


def usual_xi(team, recent):
    """The team's 11 most frequent starters over its last LINEUP_FORM lineups. `recent` is newest first. None if too few lineups."""
    counts, n = {}, 0
    for m in recent:
        if m["home"] == team:
            xi = (m.get("xi") or (None, None))[0]
        elif m["away"] == team:
            xi = (m.get("xi") or (None, None))[1]
        else:
            continue
        if not xi:
            continue
        n += 1
        for p in xi:
            counts[p] = counts.get(p, 0) + 1
        if n >= LINEUP_FORM:
            break
    if n < LINEUP_MIN:
        return None
    return set(sorted(counts, key=lambda p: -counts[p])[:11])


def missing_starters(usual, xi):
    """How many of the usual XI are not in today's XI. None when either is unknown."""
    if not usual or not xi:
        return None
    return len(usual - set(xi))


def squad_profile(team, team_matches):
    """{player: {'cls': position class, 'd': [defensive contribution in each match he played], 'starts': n}} from the team's matches so far."""
    prof = {}
    for m in team_matches:
        rows = (m.get("roster") or (None, None))[0 if m["home"] == team else 1]
        for r in rows or []:
            if not (r["s"] or r["in"]):
                continue                                   # unused substitute: did not play
            p = prof.setdefault(r["n"], {"cls": {}, "d": [], "starts": 0})
            c = pos_class(r["p"])
            if c:
                p["cls"][c] = p["cls"].get(c, 0) + (2 if r["s"] else 1)
            if r["d"] is not None:
                p["d"].append(r["d"])
            p["starts"] += 1 if r["s"] else 0
    for p in prof.values():
        p["pos"] = max(p["cls"], key=p["cls"].get) if p["cls"] else None
    return prof


def defence_check(team, today_rows, team_matches, usual):
    """Are the team's missing defenders much better than their backups?
    -> (True bad sign / False fine / None cannot tell, [text lines])"""
    if not today_rows or not usual or not any(r["s"] for r in today_rows):
        return None, ["lineup or usual XI not available"]
    prof = squad_profile(team, team_matches)
    if not any(p["d"] for p in prof.values()):
        return None, ["no defensive stats in ESPN's player data for this team"]
    xi = {r["n"] for r in today_rows if r["s"]}
    squad = {r["n"] for r in today_rows}
    notes, bad, judged, unknown = [], False, 0, 0
    for x in sorted(usual - xi):
        px = prof.get(x)
        c = px["pos"] if px else None
        if c not in DEF_CLASSES:
            continue
        dx = mean(px["d"]) if px and len(px["d"]) >= DEF_MIN_APPS else None
        pool = sorted(((mean(prof[n]["d"]), n) for n in squad
                       if n not in usual and n in prof and prof[n]["pos"] == c and len(prof[n]["d"]) >= DEF_MIN_APPS), reverse=True)
        backups = pool[:2 if c in TWO_BACKUPS else 1]
        if dx is None or not backups:
            unknown += 1
            notes.append(f"{x} ({c}) out: no usable comparison ({'no stats' if dx is None else 'no backup with stats'})")
            continue
        judged += 1
        hit = [b for b in backups if dx > 0 and dx >= DEF_RATIO * b[0]]
        bad = bad or bool(hit)
        notes.append(f"{x} ({c}) out, {dx:.1f}/game; backups " + ", ".join(f"{n} {v:.1f}" for v, n in backups)
                     + (" -> BAD" if hit else " -> ok"))
    if bad:
        return True, notes
    if judged or not unknown:
        return False, notes
    return None, notes


def ensure_saved_matches(code, want=40, max_days=150):
    """Saved matches for this competition in the cache. If there are fewer than `want` (or none), scrape the most recent finished
    ones now (day by day back from yesterday), so nothing has to be run first. Returns how many are saved."""
    import glob
    pattern = os.path.join(CACHE_DIR, f"{code}_[0-9]*.json")
    have = len(glob.glob(pattern))
    if have >= want:
        return have
    print(f"  {code}: {have} saved matches (want {want}); none or too few found, scraping recent ones now ...", flush=True)
    today, k = _today(), 1
    fmt = lambda d: d.strftime("%Y%m%d")

    def day_rows(kk):
        d = today - timedelta(days=kk)
        try:
            return _cached_rows(code, f"day_{fmt(d)}", kk >= 2, lambda: _event_rows(_get(f"{BASE}/{code}/scoreboard?dates={fmt(d)}")))
        except ConnectionError:
            return []

    def fetch(row):
        try:
            get_match(code, row[1])
        except ConnectionError:
            pass

    while have < want and k <= max_days:
        rows = [r for rs in _parallel(day_rows, list(range(k, min(k + 10, max_days + 1)))) for r in rs]
        _parallel(fetch, rows)
        have = len(glob.glob(pattern))
        k += 10
        print(f"      looked back {min(k - 1, max_days)} days, {have} matches saved", flush=True)
    return have


def probe_roster(code="eng.1", files=40):
    """Look at what ESPN really gives per player in some saved matches: position labels, starter / came-on flags, stat names.
    Run this BEFORE the long back-test, so you know the defensive comparison has data."""
    import glob
    from collections import Counter
    ensure_saved_matches(code, want=files)
    paths = sorted(glob.glob(os.path.join(CACHE_DIR, f"{code}_[0-9]*.json")))[:files]
    pos, keys, flags, rows, with_def = Counter(), Counter(), Counter(), 0, 0
    for path in paths:
        try:
            with open(path, encoding="utf-8") as f:
                js = json.load(f)
        except Exception:
            continue
        for p in js.get("players") or []:
            rows += 1
            pos[p.get("pos")] += 1
            flags["starter"] += bool(p.get("starter"))
            flags["subbedIn"] += bool(p.get("subbedIn"))
            for k in (p.get("stats") or {}):
                keys[k] += 1
            with_def += def_value(p.get("stats")) is not None
    print(f"  {code}: {len(paths)} saved matches read, {rows} player rows")
    if not rows:
        print("    ESPN returned no player rows for this competition (nothing to save)")
        return
    print(f"    starter flags {flags['starter']}, came-on flags {flags['subbedIn']}")
    print("    positions:", ", ".join(f"{k} {v}" for k, v in pos.most_common(25)))
    print("    stat names:", ", ".join(f"{k} {v}" for k, v in keys.most_common(40)) or "none")
    print(f"    rows with a defensive contribution: {with_def} ({100 * with_def / rows:.0f}%)   "
          f"mapped classes: " + ", ".join(f"{c} {n}" for c, n in Counter(pos_class(k) for k in pos.elements()).most_common()))

# ─────────────────────────────────────────────
# SELF TEST (offline)
# ─────────────────────────────────────────────

def selftest():
    ok = True

    def check(name, cond):
        nonlocal ok
        ok = ok and cond
        print(f"  [{'PASS' if cond else 'FAIL'}] {name}")

    check("quantile interpolates", abs(quantile([1, 2, 3, 4, 5], 50) - 3) < 1e-9)
    ct = (10.0, 14.0)
    check("disc: top third +1, bottom -1, middle 0",
          disc(15, ct) == 1 and disc(9, ct) == -1 and disc(12, ct) == 0)
    check("disc flipped for conceding", disc(15, ct, flip=True) == -1 and disc(9, ct, flip=True) == 1)
    check("flat league gives 0", disc(12, (12.0, 12.0)) == 0)
    check("half_down / half_up", half_down(22.6) == 22.5 and half_up(25.1) == 25.5 and half_up(25.5) == 25.5)

    # index and zones with the goals weights
    z = {"SF": 1, "CF": 0, "Vs": 1, "Vc": 0}
    check("I = 100 + 10*2 + 20*2 = 160 for two (+1,0,+1,0) teams", intensity(z, z) == 160)
    g = {"SF": 0, "CF": 1, "Vs": 0, "Vc": 1}
    check("two tight teams: 100 - 5*2 - 15*2 = 60", intensity(g, g) == 60)
    check("zones", zone(60) == "under" and zone(100) == "skip" and zone(130) == "over" and zone(129) == "skip" and zone(70) == "under" and zone(71) == "skip")
    check("over zone, clean teams -> OVER", total_check(z, z)["pick"] == "over")
    bad = {"SF": -1, "CF": 0, "Vs": 1, "Vc": 0}
    c = total_check(bad, {"SF": 1, "CF": 0, "Vs": 1, "Vc": 0})
    check("over blocked by a team with SF < 0", c["zone"] == "over" and c["pick"] is None and "form" in c["note"])
    vbad = {"SF": 1, "CF": 0, "Vs": 1, "Vc": 1}
    check("over blocked by Vc > 0",
          total_check(vbad, {"SF": 1, "CF": 0, "Vs": 1, "Vc": 0})["pick"] is None)
    check("under zone, clean teams -> UNDER", total_check(g, g)["pick"] == "under")
    check("missing team vars -> no index", total_check(None, g)["i"] is None)

    # synthetic league of 8 teams, round robin both legs
    import random
    random.seed(4)
    teams = [f"T{i}" for i in range(8)]
    base = {t: (9 + 1.2 * i) for i, t in enumerate(teams)}           # shots produced rises with i
    ms, day = [], 0
    for rnd in range(2):
        for hi, h in enumerate(teams):
            for a in teams:
                if a == h:
                    continue
                day += 1
                hs, as_ = base[h] + 1.5 + random.random(), base[a] + random.random()
                hf, af = 10 + random.random() * 4, 10 + random.random() * 4
                ms.append({"date": f"2026-09-{1 + day % 28:02d}T{day % 24:02d}:00Z", "home": h, "away": a,
                           "shots": (hs, as_), "fouls": (hf, af), "fouls1h": (hf / 2, af / 2)})
    rows = build_rows(ms)
    check("every team has a row per match", all(len(v) == 28 for v in rows.values()))
    check("venue split is kept", sum(1 for r in rows["T0"] if r["venue"] == "H") == 14)
    ctt = league_cuts(rows)
    check("cut-offs exist for all scopes", all(ctt[k][d][s] for k in KINDS for d in ("for", "against") for s in ("all", "H", "A")))
    tv_hi = team_vars(rows["T7"], "H", ctt, "shots")
    tv_lo = team_vars(rows["T0"], "A", ctt, "shots")
    check("the highest-shooting team scores SF +1", tv_hi["SF"] == 1)
    check("the lowest-shooting team scores SF -1", tv_lo["SF"] == -1)
    check("short history -> no variables", team_vars(rows["T0"][:3], "H", ctt, "shots") is None)
    ln = match_lines(ms)
    demo = {"over": 19.5, "under": 25.5, "low_top": 20.0, "mid_top": 25.0}
    global USE_FURTHER_LINE
    USE_FURTHER_LINE = True
    check("strong index moves the line one boundary",
          [pick_line(demo, "over", 155), pick_line(demo, "over", 160), pick_line(demo, "under", 45), pick_line(demo, "under", 40)]
          == [19.5, 24.5, 25.5, 20.5])
    USE_FURTHER_LINE = False
    check("further line is off by default", pick_line(demo, "over", 185) == 19.5)
    USE_FURTHER_LINE = True
    check("first half never uses the strong line", pick_line(demo, "over", 185, "fouls1h") == 19.5
          and not is_strong("under", 20, "fouls1h"))
    bad = {"SF": -1, "CF": 0, "Vs": 1, "Vc": 0}
    good = {"SF": 1, "CF": 0, "Vs": 1, "Vc": 0}
    check("first half blocked only when form and venue both contradict",
          total_check({"SF": 1, "CF": 0, "Vs": 1, "Vc": 0, "I": 0}, good, "fouls1h")["i"] is not None)
    USE_FURTHER_LINE = False
    check("lines come from match totals: over line below under line",
          ln["shots"]["over"] <= ln["shots"]["under"] and ln["shots"]["over"] % 1 == 0.5)

    # parsing a finished ESPN match into a record
    parsed = {"teams": [{"team": "A", "homeAway": "home", "stats": {"totalShots": "12", "foulsCommitted": "9"}},
                        {"team": "B", "homeAway": "away", "stats": {"totalShots": "7", "foulsCommitted": "13"}}]}
    rec = match_record("2026-11-01T15:00Z", parsed, "totalShots", "foulsCommitted")
    check("match record keeps home/away shots and fouls",
          rec["shots"] == (12.0, 7.0) and rec["fouls"] == (9.0, 13.0) and rec["home"] == "A")
    parsed["teams"][1]["stats"].pop("foulsCommitted")
    check("a match missing a stat is dropped", match_record("d", parsed, "totalShots", "foulsCommitted") is None)

    com = {"commentary": [
        {"text": "Foul by X Y (A).", "play": {"period": {"number": 1}}},
        {"text": "Foul by X Y (A).", "time": {"displayValue": "45'+2'"}},
        {"text": "Foul by Z (B).", "time": {"displayValue": "70'"}},
        {"text": "Z (B) wins a free kick in the defensive half.", "time": {"displayValue": "10'"}}]}
    check("commentary fouls split by half", parse_commentary_fouls(com) == {"A": [2, 2], "B": [0, 1]})
    sides = {"home": {"team": "A"}, "away": {"team": "B"}}
    halves = {"foul_halves": parse_commentary_fouls(com)}
    check("first half kept when totals agree", first_half_fouls(halves, sides, (2.0, 1.0)) == (2.0, 0.0))
    check("first half dropped when totals disagree", first_half_fouls(halves, sides, (9.0, 1.0)) is None)

    check("season start is read from the scoreboard",
          parse_season_start({"leagues": [{"season": {"startDate": "2026-08-01T07:00Z"}}]}).isoformat() == "2026-08-01")
    check("no season info -> None", parse_season_start({"leagues": [{}]}) is None and parse_season_start({}) is None)

    up = {"events": [{"id": 1, "date": "2026-12-06T15:00Z", "status": {"type": {"state": "pre"}},
                      "competitions": [{"competitors": [{"homeAway": "home", "team": {"displayName": "A"}},
                                                        {"homeAway": "away", "team": {"displayName": "B"}}]}]},
                     {"id": 2, "status": {"type": {"completed": True}}, "competitions": []}]}
    check("upcoming parser keeps only unplayed fixtures", [(f["home"], f["away"]) for f in parse_upcoming(up)] == [("A", "B")])

    fx = {"date": "2026-12-06T15:00Z", "home": "T7", "away": "T0"}
    lines_t = match_lines(ms)
    rep, q = fixture_report(fx, rows, ctt, lines_t)
    check("fixture_report returns text lines and a bool", isinstance(rep, list) and isinstance(q, bool))
    check("fixture with no history -> not qualifying", fixture_report({"date": "2026-12-06T15:00Z", "home": "X", "away": "Y"}, rows, ctt, lines_t)[1] is False)
    check("nine leagues plus two UEFA competitions set", len(RUN_LEAGUES) == 11 and all(resolve_code(x).split(".")[0] in
          ("eng", "ita", "esp", "ger", "fra", "por", "bel", "ned", "tur", "uefa") for x in RUN_LEAGUES))
    use_league_rules("uefa.champions")
    check("UEFA venue minimum is 2", _venue_min == 2)
    use_league_rules("eng.1")
    check("other leagues keep venue minimum 3", _venue_min == 3)

    # referee filter
    js_ref = {"gameInfo": {"officials": [{"fullName": "A One", "position": {"name": "Assistant Referee"}, "order": 2},
                                         {"fullName": "V Var", "position": {"name": "Video Assistant Referee"}, "order": 3},
                                         {"fullName": "B Two", "position": {"name": "Referee"}, "order": 1}]}}
    check("referee: the main referee is picked, not assistants or VAR", parse_referee(js_ref) == "B Two")
    check("referee: no officials -> None", parse_referee({}) is None and parse_referee({"gameInfo": {}}) is None)
    check("referee: no roles given -> order 1", parse_referee({"gameInfo": {"officials": [{"fullName": "C Three", "order": 1}]}}) == "C Three")
    lnr = {"low_top": 20.0, "mid_top": 26.0, "min": 10.0, "max": 40.0, "over": 19.5, "under": 26.5}
    pr = [{"ref": "R", "fouls": (14.0, 14.0)} for _ in range(3)]       # average 28 -> HIGH
    c = referee_check("R", pr, "fouls", lnr, "over")
    check("referee 28.0 on a 20 / 26 range is HIGH and supports an over", c["band"] == "H" and c["ok"] is True)
    check("... and contradicts an under", referee_check("R", pr, "fouls", lnr, "under")["ok"] is False)
    check("the range text marks where he fell", ">> HIGH 26.0-40 <<" in c["text"])
    pm = [{"ref": "M", "fouls": (11.0, 11.0)} for _ in range(3)]       # average 22 -> MID
    check("a MID referee is neutral and passes (only a contradicting one vetoes)", referee_check("M", pm, "fouls", lnr, "over")["view"] == "neutral"
          and referee_check("M", pm, "fouls", lnr, "over")["ok"] is True)
    check("too few matches -> no verdict", referee_check("R", pr[:2], "fouls", lnr, "over")["ok"] is None)
    check("no referee named -> no verdict", referee_check(None, pr, "fouls", lnr, "over")["ok"] is None)
    check("ref_pass: verdict True passes, n/a does not by default", ref_pass({"ref_ok": True}) and not ref_pass({"ref_ok": None}))
    parsed_r = {"teams": [{"team": "A", "homeAway": "home", "stats": {"totalShots": "12", "foulsCommitted": "9"}},
                          {"team": "B", "homeAway": "away", "stats": {"totalShots": "7", "foulsCommitted": "13"}}], "ref": "R"}
    check("match record keeps the referee", match_record("2026-11-01T15:00Z", parsed_r, "totalShots", "foulsCommitted")["ref"] == "R")

    # fatigue + lineups + defensive comparison
    A = [f"a{i}" for i in range(11)]
    B = [f"b{i}" for i in range(11)]
    pl = [{"team": "A", "name": n, "starter": True, "pos": "CD-L", "stats": {"interceptions": "2", "effectiveTackles": "3"}} for n in A] \
         + [{"team": "B", "name": n, "starter": True, "pos": "M", "stats": {}} for n in B] \
         + [{"team": "A", "name": "sub", "starter": False, "pos": "SUB"}]
    ros = roster_rows({"players": pl})
    check("XI = the eleven starters, not subs", xi_names(ros["A"]) == A and "sub" not in xi_names(ros["A"]))
    check("a short XI (10 names) counts as not published", xi_names(ros["A"][:10]) is None)
    check("defensive contribution adds the first stat of each group", def_value({"effectiveTackles": "3", "totalTackles": "9", "interceptions": "2"}) == 5.0
          and def_value({"passes": "30"}) is None)
    check("position classes", [pos_class(x) for x in ("CD-L", "CB", "LB", "RWB", "DM", "D", "SUB", "G", "CM-R", "ST")]
          == ["CB", "CB", "FB", "FB", "DM", "D", None, "GK", "M", "F"])
    prx = {"teams": [{"team": "A", "homeAway": "home", "stats": {"totalShots": "12", "foulsCommitted": "9"}},
                     {"team": "B", "homeAway": "away", "stats": {"totalShots": "7", "foulsCommitted": "13"}}], "players": pl}
    rec = match_record("2026-11-01T15:00Z", prx, "totalShots", "foulsCommitted")
    check("match record keeps (home XI, away XI) and the rosters", rec["xi"] == (A, B) and len(rec["roster"][0]) == 12)
    sched = {"A": [_dt("2026-10-01T15:00Z"), _dt("2026-10-08T19:45Z")]}
    check("rest days from the schedule (any competition)", rest_info("A", "2026-10-11T15:00Z", sched) == 2.8
          and rest_info("A", "2026-10-08T19:45Z", sched) == 7.2 and rest_info("A", "2026-10-01T15:00Z", sched) is None
          and rest_info("Z", "2026-10-11T15:00Z", sched) is None)
    recent = [{"date": f"2026-10-{20 - k:02d}T15:00Z", "home": "A", "away": "B", "xi": (A, B)} for k in range(6)]
    ux = usual_xi("A", recent)
    check("usual XI is the regular eleven", ux == set(A))
    check("too few lineups -> no usual XI", usual_xi("A", recent[:3]) is None)
    check("two regulars out = 2 missing", missing_starters(ux, A[:9] + ["x", "y"]) == 2)
    check("unknown XI -> no verdict", missing_starters(ux, None) is None and missing_starters(None, A) is None)

    def _row(n, p, s, d, came=False):
        return {"n": n, "p": p, "s": s, "in": came, "d": d}
    # team A: star CB 'cb1' (6.0/game); backups: 'bk1' 3.0, 'bk2' 5.5. Others fill the XI.
    def _mk(k, star_in):
        xi_rows = [_row(f"a{i}", "D" if i else "G", True, 1.0) for i in range(2, 11)]
        xi_rows += [_row("cb1", "CD-L", True, 6.0)] if star_in else [_row("fill", "M", True, 1.0)]
        xi_rows += [_row("a1", "CD-R", True, 4.0)]
        return {"date": f"2026-10-{20 - k:02d}T15:00Z", "home": "A", "away": "B",
                "roster": (xi_rows + [_row("bk1", "CD-L", False, 3.0, True), _row("bk2", "CD-R", False, 5.5, True)], None)}
    hist = [_mk(k, True) for k in range(6)]
    for m in hist:
        m["xi"] = (xi_names(m["roster"][0]), None)
    usual = usual_xi("A", hist)
    today = [_row(f"a{i}", "D" if i else "G", True, None) for i in range(2, 11)] + [_row("fill", "M", True, None), _row("a1", "CD-R", True, None),
             _row("bk1", "CD-L", False, None), _row("bk2", "CD-R", False, None)]
    bad, notes = defence_check("A", today, hist, usual)
    check("CB out, one of the next TWO backups is 40%+ lower -> bad", bad is True)
    only_good = [r for r in today if r["n"] != "bk1"]
    bad2, _ = defence_check("A", only_good, hist, usual)
    check("CB out, the only available backup is close (5.5 v 6.0) -> fine", bad2 is False)
    bad3, _ = defence_check("A", today[:-3] + [_row("cb1", "CD-L", True, None), _row("a1", "CD-R", True, None)], hist, usual)
    check("nobody missing -> fine", bad3 is False)
    check("no lineup -> cannot tell", defence_check("A", None, hist, usual)[0] is None)

    print("\n  ALL PASS" if ok else "\n  SOME CHECKS FAILED")
    return ok


# ===== VERIFICATION (cell 3) =====
# CELL 3: FROZEN-RULE VERIFICATION ON NEW LEAGUES (out-of-sample test of the two rules found on England / Spain / Italy).
# Run cell 1 (setup) and cell 2 (model code) first. Cell 2b is not needed.
#
# WHAT IS TESTED (frozen: nothing below the FROZEN RULES block is changed after seeing results from the new leagues):
#   RULE A  team under 1.5   : team index <= 70  + form/venue block + pass group ("same as fouls")
#   RULE B  match under 2.5  : match index <= 30 + form/venue block + pass group ("same as fouls")
# The fatigue and defence filters are NOT part of the frozen rules (they were never confirmed in both seasons, and the defence data is empty),
# so they are not computed here. That also makes this run much faster (no cups / Europe schedule scrape).
#
# HOW IT IS JUDGED: PRE-REGISTERED criteria in PASS below (edit them BEFORE the first run; the report prints a fingerprint of the frozen settings).
# Reported per league and pooled, against each league's OWN base rate, with Wilson 95% intervals and a z-test against the sum of the per-pick base rates.
#
# LEAGUES: all NEW, none of them were used when the rules were found (England, Spain, Italy) or in the earlier wide run
# (eng.2-4, esp.2, ita.2, fra.1-2, tur.1, gre.1, rou.1, cyp.1, por.1, sco.1-4, women's leagues). Codes ESPN does not know are skipped and listed.
# SEASONS: 2024/25, 2025/26 and the 2026/27 season so far (calendar-year leagues: 2024, 2025, 2026). The newest season is the cleanest sample.
#
# RUNTIME: very roughly 3-5 minutes per league-season on the first run (matches are scraped day by day), saved afterwards.
# Use FETCH_SLICE to run in batches (e.g. (0, 10), then (10, 20) ...). The report always covers everything saved so far.
from datetime import date, timedelta
import json, os, time, csv, math, hashlib

# ---------------- FROZEN RULES (do not change after the first run) ----------------
MIN_PRIOR = 60               # matches in the league season before a forecast is made
LINE_TEAM, LINE_TOTAL = 1.5, 2.5
RULE_A_INDEX = 70            # team index limit
RULE_B_INDEX = 30            # match index limit
PASS_RULE = "passes, same as fouls"
SEASON_TAG = "conv_v5"       # picks are saved per league-season under this tag (new tag: the conversion filter is part of every saved pick)

# ---------------- CONVERSION-RATE FILTER (the last filter, frozen) ----------------
# Attack conversion = goals scored / shots taken.  Defence conversion = goals conceded / shots faced.  Past matches only (season to date).
# STYLE version: a team's conversion is measured ONLY in matches against opponents of the same k-means style group as today's opponent
#   (groups come from build_kmeans on the matches before the match day; K_GROUPS = 5, as in the model code).
# Low / mid / high = bottom / middle / top third of the league's teams for that measure (and for that opponent group).
# A pairing = one team's ATTACK vs the other team's DEFENCE. It passes when both are low, or one is low and the other mid.
#   Rule A (team T v opponent O): pairing(T attack, O defence) passes.
#   Rule B: BOTH pairings pass (home attack v away defence, and away attack v home defence).
# ALL version (reference only, no style split): same thing with each team's conversion over all its matches.
MIN_VS_MATCHES = 3           # matches needed against that style group (STYLE version)
MIN_VS_SHOTS = 25            # shots needed in those matches
MIN_ALL_MATCHES = 5          # matches needed for the ALL version
MIN_BAND_TEAMS = 8           # teams needed in a league to set low/high cut-offs
PASS2 = {                    # pre-registered for the picks KEPT by the conversion filter
    "A": {"min_picks": 500, "min_hit": 0.72},
    "B": {"min_picks": 100, "min_hit": 0.75},
}
# A filtered rule PASSES only if: picks >= min_picks, hit rate >= min_hit, Wilson lower bound > base rate, AND kept picks beat the removed ones.

# ---------------- WIN RULES (DRAW NO BET: pick the team to win; a drawn match is void and left out of the picks) ----------------
# Per team, from past matches only (points: win 3, draw 1, loss 0), each variable -1 / 0 / +1 = bottom / middle / top third of the league:
#   F  (form)             = points per game over the last FORM_WINDOW matches
#   VP (venue performance)= points per game in matches at today's venue (home for the home team, away for the away team)
#   TP (tactical perf.)   = points per game against opponents of the same k-means style group as today's opponent
# W1 : both teams F = -1 and VP = -1, and their TP differs (+1 v -1)  -> pick the TP +1 team
# W2a: team X (F +1, VP -1) v team Y (F -1, VP +1)                    -> pick X (the good-form team)
# W2b: same match as W2a                                              -> pick Y (the good-venue team)   (direction was not specified: both are tested)
# W3 : team X (F -1, VP +1, TP +1) v team Y (F +1, VP -1, TP -1)       -> pick X
# CONVERSION FILTER FOR WINS: the picked (stronger) team needs a HIGH attack conversion and the other (weaker) team a LOW attack conversion.
#   Same tolerance as the unders: it passes when both are as wanted, or one is as wanted and the other mid
#   (pick high + opponent low, pick high + opponent mid, or pick mid + opponent low). Each team's conversion is measured against the other's style group.
WIN_RULES = ("W1", "W2a", "W2b", "W3")
PASS_W = {"min_picks": 200, "min_hit": 0.65}       # before the conversion filter (pre-registered; draws are void, so the bar is a draw-no-bet win rate)
PASS2_W = {"min_picks": 100, "min_hit": 0.65}      # picks KEPT by the conversion filter, which must also beat the removed ones

# ---------------- PRE-REGISTERED PASS CRITERIA (edit before the first run, not after) ----------------
PASS = {
    "A": {"min_picks": 1000, "min_hit": 0.70},
    "B": {"min_picks": 100,  "min_hit": 0.75},
}
# A rule PASSES only if ALL hold: picks >= min_picks, pooled hit rate >= min_hit, Wilson 95% lower bound > the pooled base rate of its picks.
MIN_LEAGUE_PICKS = 10        # a league is listed with a verdict-colour (beats / trails its base) only with this many picks
TICKET, TICKET_FAILS = 20, 2
for _r in ("W1", "W2a", "W2b", "W3"):
    PASS[_r] = dict(PASS_W)
    PASS2[_r] = dict(PASS2_W)

# ---------------- RUN SETTINGS ----------------
FETCH_SLICE = tuple(int(x) for x in os.environ.get("ARI_SLICE", "0,10").split(","))   # leagues to scrape in this run (indexes into LEAGUES); others are read from saved results only
TODAY = _today()
SEASON_YEARS = (2024, 2025, 2026)

# 60 candidate codes (ESPN codes; unknown ones are skipped and listed). Aim: 50 that return data.
LEAGUES = [
    # Europe, Aug-May
    "ger.1", "ger.2", "ned.1", "ned.2", "bel.1", "aut.1", "sui.1", "den.1", "pol.1", "cze.1",
    "cro.1", "srb.1", "bul.1", "hun.1", "ukr.1", "rus.1", "isr.1", "svk.1", "svn.1", "bih.1",
    "esp.3", "ita.3", "fra.3", "ger.3", "por.2", "bel.2", "tur.2", "gre.2", "aut.2", "sui.2",
    # Europe, calendar year
    "swe.1", "nor.1", "fin.1", "irl.1", "isl.1",
    # Americas, calendar year
    "usa.1", "usa.usl.1", "mex.1", "bra.1", "bra.2", "arg.1", "col.1", "chi.1", "uru.1", "par.1",
    "per.1", "ecu.1", "ven.1", "bol.1", "crc.1",
    # Asia / Oceania / Africa
    "jpn.1", "kor.1", "chn.1", "aus.1", "ind.1", "sau.1", "rsa.1", "egy.1", "mar.1", "tha.1",
]
CALENDAR = {"swe.1", "nor.1", "fin.1", "irl.1", "isl.1", "usa.1", "usa.usl.1", "mex.1", "bra.1", "bra.2", "arg.1", "col.1", "chi.1",
            "uru.1", "par.1", "per.1", "ecu.1", "ven.1", "bol.1", "crc.1", "jpn.1", "kor.1", "chn.1"}

# ---------------- FOULS RANGE BETS (match total fouls) ----------------
# 1. Each team's own history of MATCH-TOTAL fouls (both teams' fouls, in the matches it played) gives its own low / mid / high bands (thirds).
#    The bands are built from its matches OLDER than the last FOUL_RECENT, so the recent form does not define its own yardstick.
# 2. Three averages are placed on those bands: FORM (last 5 matches), VENUE (last 5 at today's venue, at least 3) and STYLE (matches against
#    opponents of today's opponent's k-means style group, at least 3). A team QUALIFIES when all three land in the SAME band.
#    The two teams do not have to be in the same band.
# 3. The band's edges (low edge, high edge) of the two teams are averaged -> one match RANGE (rounded), e.g. 12-15.
# 4. Bets: OVER (low edge - offset) and UNDER (high edge + offset), offsets 0.0 / 0.5 / 1.0 / 1.5 (0.0 = the range edge itself; a whole-number line that is hit exactly is a push = void, left out).
# 5. The PASS GROUP picks the side: an OVER needs "passes, same as fouls" to allow an over (neither team HIGH passes), an UNDER needs it to allow
#    an under (neither team LOW passes). If it allows both, both bets are taken; "decisive" = it allows exactly one.
# 6. REFEREE (last filter, reported as kept / removed): his average match-total fouls over at least FOUL_REF_MIN earlier matches (this season only)
#    on the league's thirds. OVER needs HIGH or MID, UNDER needs LOW or MID.
FOUL_MIN_HIST = 14
FOUL_RECENT = 5
FOUL_MIN_VENUE = 3
FOUL_MIN_STYLE = 3
FOUL_REF_MIN = 10
FOUL_OFFSETS = (0.0, 0.5, 1.0, 1.5)
FOUL_PASS = {"min_picks": 300}   # pre-registered: a fouls line needs 300+ bets AND a Wilson 95% lower bound above its base rate

_FROZEN_TEXT = json.dumps([MIN_PRIOR, LINE_TEAM, LINE_TOTAL, RULE_A_INDEX, RULE_B_INDEX, PASS_RULE, MIN_TEAM_GAMES,
                           FORM_WINDOW, MIN_FORM, MIN_VENUE, W_SF, W_VS, W_CF, W_VC, LOW_PCT, HIGH_PCT, PASS_MIN_GAMES,
                           K_GROUPS, MIN_VS_MATCHES, MIN_VS_SHOTS, MIN_ALL_MATCHES, MIN_BAND_TEAMS, PASS, PASS2, WIN_RULES,
                           FOUL_MIN_HIST, FOUL_RECENT, FOUL_MIN_VENUE, FOUL_MIN_STYLE, FOUL_REF_MIN, FOUL_OFFSETS, FOUL_PASS])
FINGERPRINT = hashlib.sha1(_FROZEN_TEXT.encode()).hexdigest()[:10]


os.makedirs(CACHE_DIR, exist_ok=True)   # the saved-data folder must exist before the first save (a fresh machine has none)

# ---------------- data: scores per day (same as the earlier back-test) ----------------
def _goals_day(code, d):
    path = os.path.join(CACHE_DIR, f"{code}_goals_{d:%Y%m%d}.json")
    if os.path.exists(path):
        with open(path, encoding="utf-8") as f:
            return json.load(f)
    try:
        data = _get(f"{BASE}/{code}/scoreboard?dates={d:%Y%m%d}")
    except ConnectionError:
        return []
    rows = []
    for ev in data.get("events", []):
        st = (ev.get("status") or {}).get("type") or {}
        comp = (ev.get("competitions") or [{}])[0]
        side = {c.get("homeAway"): c for c in comp.get("competitors", [])}
        if (st.get("completed") or st.get("state") == "post") and set(side) == {"home", "away"}:
            try:
                rows.append([ev.get("date", ""), side["home"]["team"]["displayName"], side["away"]["team"]["displayName"],
                             float(side["home"]["score"]), float(side["away"]["score"])])
            except (KeyError, TypeError, ValueError):
                pass
    if d < TODAY - timedelta(days=2):
        with open(path, "w", encoding="utf-8") as f:
            json.dump(rows, f)
    return rows


def goal_matches(code, start, end):
    """Season matches (passes, rosters...) with the final score put in m['shots'], so the index machinery runs on goals."""
    days = [start + timedelta(days=k) for k in range((end - start).days + 1)]
    goals = {}
    for i in range(0, len(days), 30):
        for rows in _parallel(lambda d: _goals_day(code, d), days[i:i + 30]):
            for d, h, a, hs, as_ in rows:
                goals[(d, h, a)] = (hs, as_)
    if len(goals) < 100:
        return []
    matches = load_season(code, start, end)
    out = [dict(m, shots=goals[(m["date"], m["home"], m["away"])]) for m in matches if (m["date"], m["home"], m["away"]) in goals]
    print(f"    {len(out)} of {len(matches)} matches have a score", flush=True)
    return out


def _purge_recent(code):
    """Days in the last 4 days may have been saved while matches were still unfinished: forget them so they are read again."""
    for k in range(5):
        d = TODAY - timedelta(days=k)
        for name in (f"{code}_day_{d:%Y%m%d}.json", f"{code}_goals_{d:%Y%m%d}.json"):
            p = os.path.join(CACHE_DIR, name)
            if os.path.exists(p):
                os.remove(p)


# ---------------- the frozen rules ----------------
# ---------------- conversion tables (cached per match day) ----------------
CUR = {"key": None}
_CONV = {}


def _band_map(table, group_of, min_matches, min_shots):
    """{key: -1/0/+1} using thirds across teams (per opponent group when the key is (team, group))."""
    vals = {}
    for k, (goals, shots, n) in table.items():
        if n >= min_matches and shots >= min_shots:
            vals.setdefault(group_of(k), []).append((k, goals / shots))
    out = {}
    for g, items in vals.items():
        if len(items) < MIN_BAND_TEAMS:
            continue
        ct = cuts([r for _, r in items])
        for k, r in items:
            out[k] = disc(r, ct)
    return out


def conv_info(prior, day):
    key = (CUR["key"], day)
    if key in _CONV:
        return _CONV[key]
    team_group, _, _ = build_kmeans(prior)
    att, dfn, att_all, dfn_all = {}, {}, {}, {}

    def add(tab, k, a, b):
        r = tab.setdefault(k, [0.0, 0.0, 0])
        r[0] += a
        r[1] += b
        r[2] += 1

    for m in prior:
        st = m.get("stats")
        if not st:
            continue
        sh = [_stat((st[i] or {}).get("totalShots")) for i in (0, 1)]
        if sh[0] is None or sh[1] is None:
            continue
        g = m["shots"]
        for i, (team, opp) in enumerate(((m["home"], m["away"]), (m["away"], m["home"]))):
            gf, ga, sf, sa = g[i], g[1 - i], sh[i], sh[1 - i]
            add(att_all, team, gf, sf)
            add(dfn_all, team, ga, sa)
            go = team_group.get(opp)
            if go is not None:
                add(att, (team, go), gf, sf)
                add(dfn, (team, go), ga, sa)
    info = {"group": team_group,
            "att": _band_map(att, lambda k: k[1], MIN_VS_MATCHES, MIN_VS_SHOTS),
            "dfn": _band_map(dfn, lambda k: k[1], MIN_VS_MATCHES, MIN_VS_SHOTS),
            "att_all": _band_map(att_all, lambda k: 0, MIN_ALL_MATCHES, 50),
            "dfn_all": _band_map(dfn_all, lambda k: 0, MIN_ALL_MATCHES, 50)}
    _CONV[key] = info
    return info


def _pair_ok(b1, b2):
    """attack band v defence band: both low, or one low and one mid. None = no data."""
    if b1 is None or b2 is None:
        return None
    return b1 <= 0 and b2 <= 0 and min(b1, b2) == -1


def conversion_flags(rule, home, away, side, info):
    """-> (style version, all version): True keeps the pick, False removes it, None = not enough data."""
    gh, ga = info["group"].get(home), info["group"].get(away)

    def style(att_team, att_opp_group, def_team, def_opp_group):
        if att_opp_group is None or def_opp_group is None:
            return None
        return _pair_ok(info["att"].get((att_team, att_opp_group)), info["dfn"].get((def_team, def_opp_group)))

    def allv(att_team, def_team):
        return _pair_ok(info["att_all"].get(att_team), info["dfn_all"].get(def_team))

    def both(x, y):
        return None if x is None or y is None else (x and y)

    if rule == "A":
        t, o = (home, away) if side == "H" else (away, home)
        gt, go = (gh, ga) if side == "H" else (ga, gh)
        return style(t, go, o, gt), allv(t, o)
    return (both(style(home, ga, away, gh), style(away, gh, home, ga)),
            both(allv(home, away), allv(away, home)))


def _bands_of(d, group_of=lambda k: 0):
    by = {}
    for k, v in d.items():
        by.setdefault(group_of(k), []).append((k, v))
    out = {}
    for g, items in by.items():
        if len(items) < MIN_BAND_TEAMS:
            continue
        ct = cuts([v for _, v in items])
        for k, v in items:
            out[k] = disc(v, ct)
    return out


def win_info(prior, day, team_group):
    key = (CUR["key"], "w", day)
    if key in _CONV:
        return _CONV[key]
    rows = {}
    for m in sorted(prior, key=lambda m: m["date"], reverse=True):
        hg, ag = m["shots"]
        rows.setdefault(m["home"], []).append(("H", m["away"], 3 if hg > ag else 1 if hg == ag else 0))
        rows.setdefault(m["away"], []).append(("A", m["home"], 3 if ag > hg else 1 if hg == ag else 0))
    f, vh, va, tp = {}, {}, {}, {}
    for t, rs in rows.items():
        if len(rs) >= MIN_FORM:
            f[t] = mean([p for _, _, p in rs[:FORM_WINDOW]])
        for ven, store in (("H", vh), ("A", va)):
            x = [p for v, _, p in rs if v == ven]
            if len(x) >= MIN_VENUE:
                store[t] = mean(x)
        by_g = {}
        for _, o, p in rs:
            g = team_group.get(o)
            if g is not None:
                by_g.setdefault(g, []).append(p)
        for g, x in by_g.items():
            if len(x) >= MIN_VS_MATCHES:
                tp[(t, g)] = mean(x)
    info = {"F": _bands_of(f), "VPH": _bands_of(vh), "VPA": _bands_of(va), "TP": _bands_of(tp, lambda k: k[1])}
    _CONV[key] = info
    return info


def _pair_win(b_pick, b_opp):
    """wins: pick's attack band must be high, the opponent's attack band low; one of the two may be mid. None = no data."""
    if b_pick is None or b_opp is None:
        return None
    return b_pick >= 0 and b_opp <= 0 and (b_pick == 1 or b_opp == -1)


def conversion_flags_win(home, away, side, info):
    t, o = (home, away) if side == "H" else (away, home)
    gt, go = info["group"].get(t), info["group"].get(o)
    style = None
    if gt is not None and go is not None:
        style = _pair_win(info["att"].get((t, go)), info["att"].get((o, gt)))
    return style, _pair_win(info["att_all"].get(t), info["att_all"].get(o))


def win_picks(home, away, prior, day, g_h, g_a):
    if g_h == g_a:      # draw no bet: a drawn match is void (stake returned), so it is not a pick
        return []
    info = conv_info(prior, day)
    w = win_info(prior, day, info["group"])
    gh, ga = info["group"].get(home), info["group"].get(away)

    def tri(team, side, opp_group):
        f = w["F"].get(team)
        vp = (w["VPH"] if side == "H" else w["VPA"]).get(team)
        tp = w["TP"].get((team, opp_group)) if opp_group is not None else None
        return f, vp, tp

    h, a = tri(home, "H", ga), tri(away, "A", gh)
    hw = sum(m["shots"][0] > m["shots"][1] for m in prior)
    aw = sum(m["shots"][1] > m["shots"][0] for m in prior)
    dec = hw + aw      # base rate = share of DECISIVE past matches won by that side (draws left out)
    chance = {"H": hw / dec if dec else 0.5, "A": aw / dec if dec else 0.5}
    res = {"H": g_h > g_a, "A": g_a > g_h}
    teams = {"H": home, "A": away}
    out = []

    def add(rule, side):
        out.append({"rule": rule, "d": day, "who": teams[side], "idx": 0, "won": res[side], "chance": chance[side]})

    if None not in h[:2] and None not in a[:2]:
        if h[0] == -1 and h[1] == -1 and a[0] == -1 and a[1] == -1 and h[2] is not None and a[2] is not None:
            if h[2] == 1 and a[2] == -1:
                add("W1", "H")
            elif a[2] == 1 and h[2] == -1:
                add("W1", "A")
        for x, y, sx, sy in ((h, a, "H", "A"), (a, h, "A", "H")):
            if x[0] == 1 and x[1] == -1 and y[0] == -1 and y[1] == 1:
                add("W2a", sx)
                add("W2b", sy)
            if x[2] is not None and y[2] is not None and x[0] == -1 and x[1] == 1 and x[2] == 1 and y[0] == 1 and y[1] == -1 and y[2] == -1:
                add("W3", sx)
    return out


def _foul_hist(prior, day):
    key = (CUR["key"], "fh", day)
    if key in _CONV:
        return _CONV[key]
    h = {}
    for m in sorted(prior, key=lambda m: m["date"], reverse=True):
        tot = sum(m["fouls"])
        h.setdefault(m["home"], []).append(("H", m["away"], tot))
        h.setdefault(m["away"], []).append(("A", m["home"], tot))
    _CONV[key] = h
    return h


def _foul_team(hist, venue, opp_group, group):
    """-> (band, low edge, high edge) when form, venue and style all fall in the same band of the team's own range, else None."""
    if len(hist) < FOUL_MIN_HIST or opp_group is None:
        return None
    older = [t for _, _, t in hist[FOUL_RECENT:]]
    ct = cuts(older)
    ven = [t for v, _, t in hist if v == venue][:FOUL_RECENT]
    sty = [t for _, o, t in hist if group.get(o) == opp_group]
    if len(ven) < FOUL_MIN_VENUE or len(sty) < FOUL_MIN_STYLE:
        return None
    b = (disc(mean([t for _, _, t in hist[:FOUL_RECENT]]), ct), disc(mean(ven), ct), disc(mean(sty), ct))
    if not (b[0] == b[1] == b[2]):
        return None
    lo_e, hi_e = {-1: (min(older), ct[0]), 0: (ct[0], ct[1]), 1: (ct[1], max(older))}[b[0]]
    return b[0], lo_e, hi_e


def foul_picks(game, prior, day, pb):
    if pb is None:
        return []
    over_ok = _avoid({"pick": "over", "pb": pb}, PASS_RULE) is True
    under_ok = _avoid({"pick": "under", "pb": pb}, PASS_RULE) is True
    if not (over_ok or under_ok):
        return []
    info = conv_info(prior, day)
    group = info["group"]
    home, away = game["home"], game["away"]
    hist = _foul_hist(prior, day)
    a = _foul_team(hist.get(home, []), "H", group.get(away), group)
    b = _foul_team(hist.get(away, []), "A", group.get(home), group)
    if a is None or b is None:
        return []
    lo, hi = round((a[1] + b[1]) / 2), round((a[2] + b[2]) / 2)
    tots = [sum(m["fouls"]) for m in prior]
    total = sum(game["fouls"])
    ref, ref_flag = game.get("ref"), None
    if ref:
        rt = [sum(m["fouls"]) for m in prior if m.get("ref") == ref]
        if len(rt) >= FOUL_REF_MIN:
            rb = disc(mean(rt), cuts(tots))
            ref_flag = {"O": rb >= 0, "U": rb <= 0}
    decisive = over_ok != under_ok
    mkey = (CUR["key"], "ml", day)
    if mkey not in _CONV:
        _CONV[mkey] = match_lines(prior).get("fouls")
    lgl = _CONV[mkey]
    out = []
    for off in FOUL_OFFSETS:
        for side, ok in (("O", over_ok), ("U", under_ok)):
            if not ok:
                continue
            line = lo - off if side == "O" else hi + off
            if total == line:
                continue                      # push: the stake is returned, not a bet
            won = total > line if side == "O" else total < line
            ow, ol = sum(t > line for t in tots), sum(t < line for t in tots)
            chance = (ow if side == "O" else ol) / (ow + ol) if ow + ol else 0.5
            lg_line = None if not lgl else (lgl["over"] if side == "O" else lgl["under"])
            lg_won = None if lg_line is None or total == lg_line else (total > lg_line if side == "O" else total < lg_line)
            out.append({"rule": f"F{side}{off}", "d": day, "who": f"{home} v {away}", "idx": hi - lo, "won": won, "chance": chance,
                        "ref": None if ref_flag is None else ref_flag[side], "dec": decisive, "lo": lo, "hi": hi, "side": side, "line": line,
                        "lg_line": lg_line, "lg_won": lg_won})
    return out



def frozen_picks(game, prior, uni):
    """Picks of rule A (both teams) and rule B for one match. uni = counters of ALL eligible matches (the league's own base rate)."""
    rows = build_rows(prior)
    home, away = game["home"], game["away"]
    if home not in rows or away not in rows or min(len(rows[home]), len(rows[away])) < MIN_TEAM_GAMES:
        return []
    ct = league_cuts(rows)
    hv, av = team_vars(rows[home], "H", ct, "shots"), team_vars(rows[away], "A", ct, "shots")
    before = [v for m in prior for v in m["shots"]]
    if hv is None or av is None or len(before) < 40:
        return []
    bands = pass_bands(prior)
    pb = [bands[home], bands[away]] if home in bands and away in bands else None
    chance_team = sum(v < LINE_TEAM for v in before) / len(before)
    chance_total = sum((m["shots"][0] + m["shots"][1]) < LINE_TOTAL for m in prior) / len(prior)
    day = game["date"][:10]
    g_h, g_a = game["shots"]
    uni["team_n"] += 2
    uni["team_w"] += (g_h < LINE_TEAM) + (g_a < LINE_TEAM)
    uni["tot_n"] += 1
    uni["tot_w"] += (g_h + g_a) < LINE_TOTAL
    passing = _avoid({"pick": "under", "pb": pb}, PASS_RULE) is True
    out = []
    for team, own, opp, goals in ((home, hv, av, g_h), (away, av, hv, g_a)):
        i = team_index(own, opp)
        if i <= RULE_A_INDEX and passing and not team_blocked(own, opp, "under"):
            out.append({"rule": "A", "d": day, "who": team, "idx": round(i), "won": goals < LINE_TEAM, "chance": chance_team})
    i_t = intensity(hv, av)
    if i_t <= RULE_B_INDEX and passing and form_ok(hv, av, "under") and venue_ok(hv, av, "under"):
        out.append({"rule": "B", "d": day, "who": f"{home} v {away}", "idx": round(i_t), "won": (g_h + g_a) < LINE_TOTAL, "chance": chance_total})
    out += win_picks(home, away, prior, day, g_h, g_a)
    foul = foul_picks(game, prior, day, pb)
    if out:
        info = conv_info(prior, day)
        for p in out:
            side = "H" if p["who"] == home else "A"
            if p["rule"] in WIN_RULES:
                p["cv"], p["cvo"] = conversion_flags_win(home, away, side, info)
            else:
                p["cv"], p["cvo"] = conversion_flags(p["rule"], home, away, side, info)
    return out + foul


def season_specs(code):
    specs = []
    for y in SEASON_YEARS:
        if code in CALENDAR:
            name, s0, s1, t0 = str(y), date(y, 1, 1), date(y, 12, 31), date(y, 5, 1)
        else:
            name, s0, s1, t0 = f"{y}/{str(y + 1)[2:]}", date(y, 7, 15), date(y + 1, 5, 31), date(y, 10, 1)
        if t0 > TODAY:
            continue
        done = s1 < TODAY - timedelta(days=4)
        specs.append((name, s0, min(s1, TODAY), t0, min(s1, TODAY), done))
    return specs


def _save_path(code, name):
    return os.path.join(CACHE_DIR, f"frozen_{SEASON_TAG}_{code}_{name.replace('/', '-')}.json")


def compute_season(code, name, s0, s1, t0, t1, done):
    CUR["key"] = (code, name)
    _CONV.clear()
    if not done:
        _purge_recent(code)
    use_league_rules(code)
    matches = goal_matches(code, s0, s1)
    if len(matches) < 100:
        return None
    cov = {"matches": len(matches),
           "passes": sum(1 for m in matches if all(_stat(((m.get("stats") or ({}, {}))[i]).get("totalPasses")) is not None for i in (0, 1)))}
    uni = {"team_n": 0, "team_w": 0, "tot_n": 0, "tot_w": 0}
    picks = []
    for game in sorted((m for m in matches if t0.isoformat() <= m["date"][:10] <= t1.isoformat()), key=lambda m: m["date"]):
        prior = [m for m in matches if m["date"][:10] < game["date"][:10]]
        if len(prior) >= MIN_PRIOR:
            picks += frozen_picks(game, prior, uni)
    return {"picks": picks, "uni": uni, "cov": cov, "done": done}


# ---------------- statistics ----------------
def wilson(w, n, z=1.96):
    if n == 0:
        return (0.0, 0.0)
    p = w / n
    d = 1 + z * z / n
    c = p + z * z / (2 * n)
    a = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n))
    return ((c - a) / d, (c + a) / d)


def vs_base(sel):
    """(wins, n, hit, base, z, one-sided p) where base = mean of the per-pick base rates (what chance alone would give)."""
    n = len(sel)
    if not n:
        return 0, 0, None, None, None, None
    w = sum(1 for x in sel if x["won"])
    exp = sum(x["chance"] for x in sel)
    var = sum(x["chance"] * (1 - x["chance"]) for x in sel)
    z = (w - exp) / math.sqrt(var) if var > 0 else 0.0
    return w, n, w / n, exp / n, z, 0.5 * math.erfc(z / math.sqrt(2))


def _ticket_lines(sel):
    sel = sorted(sel, key=lambda x: (x["d"], x["who"]))
    blocks = [sel[i:i + TICKET] for i in range(0, len(sel) - TICKET + 1, TICKET)]
    if not blocks:
        return f"    not enough picks for one ticket of {TICKET}"
    ok = sum(1 for b in blocks if sum(not x["won"] for x in b) <= TICKET_FAILS)
    run = best = 0
    for x in sel:
        run = 0 if x["won"] else run + 1
        best = max(best, run)
    return f"    tickets of {TICKET} (up to {TICKET_FAILS} may fail): {ok}/{len(blocks)} worked   longest losing streak: {best}"


def verdict(rule, sel):
    w, n, hit, base, z, p = vs_base(sel)
    crit = PASS[rule]
    if n == 0:
        return "NO PICKS"
    lo, _ = wilson(w, n)
    checks = [(f"picks >= {crit['min_picks']}", n >= crit["min_picks"]),
              (f"hit rate >= {100 * crit['min_hit']:.0f}%", hit >= crit["min_hit"]),
              (f"Wilson lower bound {100 * lo:.1f}% > base {100 * base:.1f}%", lo > base)]
    head = "PASS" if all(ok for _, ok in checks) else ("NOT ENOUGH PICKS YET" if n < crit["min_picks"] and all(ok for _, ok in checks[1:]) else "FAIL")
    return head + "   (" + "; ".join(f"{t}: {'yes' if ok else 'NO'}" for t, ok in checks) + ")"


# ---------------- report ----------------
def build_report(results, skipped, not_fetched):
    name_of = {"A": f"RULE A: team under {LINE_TEAM:g}, index <= {RULE_A_INDEX} + block + pass group",
               "B": f"RULE B: match total under {LINE_TOTAL:g}, index <= {RULE_B_INDEX} + block + pass group"}
    allp = [dict(p, league=c, season=s) for (c, s), r in results.items() for p in r["picks"]]
    out = [f"FROZEN-RULE VERIFICATION ON NEW LEAGUES   run date {TODAY.isoformat()}   frozen-settings fingerprint {FINGERPRINT}",
           f"  leagues with saved results: {len({c for c, _ in results})} of {len(LEAGUES)} candidates   "
           f"league-seasons: {len(results)}   skipped: {len(skipped)}   not fetched yet: {not_fetched}",
           f"  Pre-registered: A needs >= {PASS['A']['min_picks']} picks and >= {100 * PASS['A']['min_hit']:.0f}%;  "
           f"B needs >= {PASS['B']['min_picks']} picks and >= {100 * PASS['B']['min_hit']:.0f}%;  both need the Wilson 95% lower bound above the base rate."]
    seasons = sorted({s for _, s in results})
    for rule in ("A", "B"):
        sel = [p for p in allp if p["rule"] == rule]
        w, n, hit, base, z, pv = vs_base(sel)
        out.append(f"\n===== {name_of[rule]} =====")
        if not n:
            out.append("    no picks")
            continue
        lo, hi = wilson(w, n)
        out.append(f"    POOLED: {w}/{n} won, {100 * hit:.1f}%   95% interval {100 * lo:.1f}-{100 * hi:.1f}%   base rate of these picks {100 * base:.1f}%   "
                   f"edge {100 * (hit - base):+.1f} pts   z {z:+.2f}   p (one-sided) {pv:.4f}")
        out.append(f"    VERDICT: {verdict(rule, sel)}")
        out.append(_ticket_lines(sel))
        out.append("    by season (all leagues pooled):")
        for s in sorted({p["season"] for p in sel}):
            ss = [p for p in sel if p["season"] == s]
            sw, sn, sh, sb, sz, _ = vs_base(ss)
            out.append(f"      {s:<9}{sw}/{sn} won ({100 * sh:.1f}%)   base {100 * sb:.1f}%   edge {100 * (sh - sb):+.1f}   z {sz:+.2f}")
        out.append(f"    by league (picks over both/all seasons; 'league base' = share of ALL eligible matches that would have won):")
        out.append(f"      {'league':<12}{'picks':<7}{'won':<6}{'hit %':<8}{'pick base %':<13}{'league base %':<15}{'z':<7}result")
        beats = trails = small = hot = 0
        per = []
        for c in sorted({p["league"] for p in sel}):
            ls = [p for p in sel if p["league"] == c]
            lw, ln, lh, lb, lz, _ = vs_base(ls)
            uni = {"n": 0, "w": 0}
            for (cc, s), r in results.items():
                if cc == c:
                    uni["n"] += r["uni"]["team_n" if rule == "A" else "tot_n"]
                    uni["w"] += r["uni"]["team_w" if rule == "A" else "tot_w"]
            lg = uni["w"] / uni["n"] if uni["n"] else None
            if ln < MIN_LEAGUE_PICKS:
                tag = "too few picks"
                small += 1
            else:
                ref = lg if lg is not None else lb
                tag = "beats own base" if lh > ref else "trails own base"
                beats += lh > ref
                trails += lh <= ref
                hot += lz > 1.645
            per.append((ln, f"      {c:<12}{ln:<7}{lw:<6}{100 * lh:<8.1f}{100 * lb:<13.1f}{(100 * lg if lg is not None else float('nan')):<15.1f}{lz:<+7.2f}{tag}"))
        out += [line for _, line in sorted(per, key=lambda t: -t[0])]
        listed = beats + trails
        out.append(f"    leagues with >= {MIN_LEAGUE_PICKS} picks: {listed}   beat own base: {beats}   trailed: {trails}   too small: {small}")
        if listed:
            out.append(f"    leagues with z > 1.645 (one-sided 5%): {hot} of {listed}   (about {0.05 * listed:.1f} are expected by chance alone)")

    out.append("\n===== DATA COVERAGE (pass group needs passing data; no passing data = no pick) =====")
    out.append(f"    {'league':<12}{'season':<9}{'matches':<9}{'with passes':<13}eligible matches (team games / matches)")
    for (c, s), r in sorted(results.items()):
        cv = r["cov"]
        out.append(f"    {c:<12}{s:<9}{cv['matches']:<9}{cv['passes']:<13}{r['uni']['team_n']} / {r['uni']['tot_n']}{'' if r['done'] else '   (season in progress)'}")
    out.append(f"\n===== SKIPPED (no ESPN data, no shots/fouls stats, or under 100 scored matches): {len(skipped)} =====")
    out.append("  " + ", ".join(skipped) if skipped else "  none")
    out.append("\nReading this: the frozen rules were found on England, Spain and Italy. Only these new leagues count as a test. A pooled hit rate above the base rate "
               "but below the pre-registered bar is a FAIL, not a near miss. Do not change thresholds and re-run on the same data.")
    return "\n".join(out)


def _two_prop(w1, n1, w2, n2):
    if not n1 or not n2:
        return None
    p = (w1 + w2) / (n1 + n2)
    se = math.sqrt(p * (1 - p) * (1 / n1 + 1 / n2))
    return (w1 / n1 - w2 / n2) / se if se > 0 else 0.0


def _row(label, sel):
    w, n, hit, base, z, _ = vs_base(sel)
    if not n:
        return f"      {label:<46}no picks"
    lo, hi = wilson(w, n)
    return (f"      {label:<46}{w}/{n} won {100 * hit:.1f}%  (95% {100 * lo:.1f}-{100 * hi:.1f})  base {100 * base:.1f}%  "
            f"edge {100 * (hit - base):+.1f}  z {z:+.2f}")


def conv_report(results):
    allp = [dict(p, league=c, season=s) for (c, s), r in results.items() for p in r["picks"]]
    out = ["\n\n############ CONVERSION-RATE FILTER (last filter) ############",
           "  STYLE = conversion measured against opponents of the same k-means style group (the filter you chose).",
           "  ALL = conversion over all matches, no style split (reference only, to see whether the style split helps)."]
    out.append("  WINS: the picked team's attack conversion must be high and the other team's low (one of them may be mid).")
    names = (("A", "RULE A  team under 1.5"), ("B", "RULE B  match total under 2.5"),
             ("W1", "RULE W1  both weak on form+venue, tactics decide -> WIN (draw no bet)"), ("W2a", "RULE W2a  good form/bad venue v bad form/good venue -> pick good FORM (draw no bet)"),
             ("W2b", "RULE W2b  same matches -> pick good VENUE (draw no bet)"), ("W3", "RULE W3  bad form, good venue+tactics v good form, bad venue+tactics -> WIN (draw no bet)"))
    for rule, nm in names:
        sel = [p for p in allp if p["rule"] == rule]
        out.append(f"\n===== {nm}: stages =====")
        if not sel:
            out.append("      no picks")
            continue
        out.append(_row("stage 0: rule as before", sel))
        if rule in WIN_RULES:
            out.append("      STAGE 0 VERDICT: " + verdict(rule, sel))
            for s in sorted({p["season"] for p in sel}):
                out.append(_row(f"  {s}", [p for p in sel if p["season"] == s]))
        for flag, tag in (("cv", "STYLE"), ("cvo", "ALL")):
            test = [p for p in sel if p.get(flag) is not None]
            kept = [p for p in test if p[flag]]
            gone = [p for p in test if not p[flag]]
            out.append(f"    -- {tag} version --   testable {len(test)} of {len(sel)} picks (rest: not enough data)")
            out.append(_row("testable picks, before the filter", test))
            out.append(_row("KEPT by the filter", kept))
            out.append(_row("REMOVED by the filter", gone))
            kw, kn = sum(p["won"] for p in kept), len(kept)
            gw, gn = sum(p["won"] for p in gone), len(gone)
            z = _two_prop(kw, kn, gw, gn)
            if z is not None:
                out.append(f"      kept minus removed: {100 * (kw / kn - gw / gn):+.1f} pts   z {z:+.2f}   (positive = the filter removes the worse picks)")
            if tag == "STYLE":
                crit = PASS2[rule]
                if kn:
                    lo, _ = wilson(kw, kn)
                    base = vs_base(kept)[3]
                    checks = [(f"picks >= {crit['min_picks']}", kn >= crit["min_picks"]),
                              (f"hit >= {100 * crit['min_hit']:.0f}%", kw / kn >= crit["min_hit"]),
                              (f"Wilson lower {100 * lo:.1f}% > base {100 * base:.1f}%", lo > base),
                              ("kept beat removed", gn > 0 and kw / kn > gw / gn)]
                    head = "PASS" if all(ok for _, ok in checks) else "FAIL"
                    out.append(f"      VERDICT (STYLE, kept picks): {head}   (" + "; ".join(f"{t}: {'yes' if ok else 'NO'}" for t, ok in checks) + ")")
                out.append("      kept picks by season:")
                for s in sorted({p["season"] for p in kept}):
                    out.append(_row(f"  {s}", [p for p in kept if p["season"] == s]))
    return "\n".join(out)


def foul_report(results):
    allp = [dict(p, league=c, season=s) for (c, s), r in results.items() for p in r["picks"]]
    out = ["\n\n############ FOULS RANGE BETS (team bands -> match range -> over / under; the pass group picks the side) ############",
           f"  Team qualifies when form, venue and style averages land in the same band of its OWN range. Offsets {FOUL_OFFSETS} = how far outside the range edge the line sits.",
           f"  Pre-registered: a line needs {FOUL_PASS['min_picks']}+ bets and a Wilson 95% lower bound above its base rate. Fair odds = 1 / hit rate (the price you need)."]
    for side, nm in (("O", "OVER  (line = range low edge - offset)"), ("U", "UNDER (line = range high edge + offset)")):
        for off in FOUL_OFFSETS:
            sel = [p for p in allp if p["rule"] == f"F{side}{off}"]
            out.append(f"\n===== {nm}, offset {off} =====")
            if not sel:
                out.append("      no bets")
                continue
            w, n, hit, base, z, _ = vs_base(sel)
            lo, _hi = wilson(w, n)
            ok = n >= FOUL_PASS["min_picks"] and lo > base
            out.append(_row("all bets (pass group allows this side)", sel) + f"   fair odds {1 / hit:.2f}")
            out.append(f"      VERDICT: {'PASS' if ok else 'FAIL'}   (bets >= {FOUL_PASS['min_picks']}: {'yes' if n >= FOUL_PASS['min_picks'] else 'NO'}; "
                       f"Wilson lower {100 * lo:.1f}% > base {100 * base:.1f}%: {'yes' if lo > base else 'NO'})   average range width {sum(p['idx'] for p in sel) / n:.1f} fouls")
            dec = [p for p in sel if p["dec"]]
            if dec:
                out.append(_row("pass group decisive (allows only this side)", dec))
            kept = [p for p in sel if p["ref"] is True]
            gone = [p for p in sel if p["ref"] is False]
            out.append(_row("referee SUPPORTS (kept)", kept))
            out.append(_row("referee CONTRADICTS (removed)", gone))
            kn, gn = len(kept), len(gone)
            if kn and gn:
                zz = _two_prop(sum(p["won"] for p in kept), kn, sum(p["won"] for p in gone), gn)
                out.append(f"      kept minus removed: {100 * (sum(p['won'] for p in kept) / kn - sum(p['won'] for p in gone) / gn):+.1f} pts   z {zz:+.2f}")
            out.append("      by season:")
            for s in sorted({p["season"] for p in sel}):
                out.append(_row(f"  {s}", [p for p in sel if p["season"] == s]))
    return "\n".join(out)


def foul_compare(results):
    """Is our line more FAVOURABLE than the league line? Favourable = the longer price: an OVER line HIGHER than the league's over line,
    an UNDER line LOWER than the league's under line. Every bet counts, whatever any other forecast says."""
    allp = [dict(p, league=c, season=s) for (c, s), r in results.items() for p in r["picks"]]
    out = ["\n\n############ OUR LINE v THE LEAGUE LINE (is the new line more favourable?) ############",
           "  League line = from the league's own match totals before the game: OVER = just over the top of the low third, UNDER = just over the top of the middle third.",
           "  Favourable = longer price: an OVER line HIGHER than the league's, an UNDER line LOWER than the league's (gain in fouls, positive = more favourable).",
           "  'league line, same matches' = what the league line would have scored on exactly the same matches (a push there is left out)."]

    def gain(p):
        return (p["line"] - p["lg_line"]) if p["side"] == "O" else (p["lg_line"] - p["line"])

    for side, nm in (("O", "OVER"), ("U", "UNDER")):
        for off in FOUL_OFFSETS:
            sel = [p for p in allp if p["rule"] == f"F{side}{off}" and p.get("lg_line") is not None]
            out.append(f"\n===== {nm}, offset {off} =====")
            if not sel:
                out.append("      no bets")
                continue
            g = sorted(gain(p) for p in sel)
            more, same, less = sum(x > 1e-9 for x in g), sum(abs(x) <= 1e-9 for x in g), sum(x < -1e-9 for x in g)
            out.append(f"      {len(sel)} bets: our line more favourable in {more} ({100 * more / len(sel):.0f}%), equal in {same}, less favourable in {less}   "
                       f"average gain {sum(g) / len(g):+.2f} fouls   median {g[len(g) // 2]:+.1f}")
            both = [p for p in sel if p["lg_won"] is not None]
            out.append(_row("our line", sel))
            if both:
                lw = sum(p["lg_won"] for p in both)
                ow = sum(p["won"] for p in both)
                out.append(f"      league line, same matches                     {lw}/{len(both)} won {100 * lw / len(both):.1f}%   fair odds {len(both) / max(lw, 1):.2f}"
                           f"   (ours on the same matches: {100 * ow / len(both):.1f}%, fair odds {len(both) / max(ow, 1):.2f})")
            if off in (0.0, 1.0):
                out.append(f"      by league (offset {off}):")
                out.append(f"        {'league':<12}{'bets':<6}{'more fav %':<12}{'avg gain':<10}{'our hit %':<11}{'league-line hit %'}")
                rows_ = []
                for lg in sorted({p["league"] for p in sel}):
                    ls = [p for p in sel if p["league"] == lg]
                    gg = [gain(p) for p in ls]
                    lb = [p for p in ls if p["lg_won"] is not None]
                    rows_.append((len(ls), f"        {lg:<12}{len(ls):<6}{100 * sum(x > 1e-9 for x in gg) / len(ls):<12.0f}{sum(gg) / len(gg):<+10.2f}"
                                  f"{100 * sum(p['won'] for p in ls) / len(ls):<11.1f}{(100 * sum(p['lg_won'] for p in lb) / len(lb)) if lb else float('nan'):.1f}"))
                out += [t for _, t in sorted(rows_, key=lambda r: -r[0])]
    return "\n".join(out)


def save_csv(results):
    folder = reports_folder()
    p1 = os.path.join(folder, f"frozen_picks_{TODAY.isoformat()}.csv")
    with open(p1, "w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow(["rule", "league", "season", "date", "who", "index", "won", "pick_base_rate", "conv_style", "conv_all"])
        for (c, s), r in sorted(results.items()):
            for p in sorted(r["picks"], key=lambda x: (x["d"], x["who"])):
                w.writerow([p["rule"], c, s, p["d"], p["who"], p["idx"], int(p["won"]), f"{p['chance']:.4f}",
                            "" if p.get("cv") is None else int(p["cv"]), "" if p.get("cvo") is None else int(p["cvo"])])
    return p1


# ---------------- REFEREE-LED FOULS TEST (separate from the frozen rules; top leagues) ----------------
REFT_LEAGUES = [c for c in RUN_LEAGUES if not c.startswith("uefa.")]
REFT_SEASONS = [("2024/25", date(2024, 7, 15), date(2025, 5, 31)),
           ("2025/26", date(2025, 7, 15), date(2026, 5, 31))]
REFT_MINS = (3, 5)                       # games a referee needs before his average counts
REFT_TESTS = ("1: both", "2: one + MID")


def reft_which(pick, a, b):
    """a, b = passing bands (-1 low, 0 mid, 1 high). Under wants high passing, over wants low."""
    want = 1 if pick == "under" else -1
    if a == want and b == want:
        return REFT_TESTS[0]
    if sorted((a, b)) == sorted((want, 0)):
        return REFT_TESTS[1]
    return None


def reft_picks_for(game, prior):
    home, away = game["home"], game["away"]
    for team in (home, away):
        if sum(team in (m["home"], m["away"]) for m in prior) < MIN_TEAM_GAMES:
            return []
    bands = pass_bands(prior)
    if home not in bands or away not in bands:
        return []
    lines, out = match_lines(prior), []
    for kind in ("fouls", "fouls1h"):
        ln = lines.get(kind)
        if not ln or not game.get(kind) or not game.get("ref"):
            continue
        ref = [sum(m[kind]) for m in prior if m.get("ref") == game["ref"] and m.get(kind)]
        if not ref:
            continue
        pick = {"L": "under", "H": "over"}.get(_band(mean(ref), ln))
        test = pick and reft_which(pick, bands[home], bands[away])
        if not test:
            continue
        line = ln[pick]
        hit = lambda t: t > line if pick == "over" else t < line
        before = [sum(m[kind]) for m in prior if m.get(kind)]
        out.append({"kind": kind, "pick": pick, "test": test, "ref_n": len(ref),
                    "won": hit(sum(game[kind])), "chance": sum(map(hit, before)) / len(before)})
    return out


def reft_row(sel):
    if not sel:
        return "no picks"
    won, n = sum(p["won"] for p in sel), len(sel)
    return f"{won}/{n} won ({100 * won / n:.0f}%)   any match {100 * sum(p['chance'] for p in sel) / n:.0f}%"


def reft_report(picks):
    for ref_min in REFT_MINS:
        print(f"\n===== referee needs {ref_min} games =====")
        for kind in ("fouls", "fouls1h"):
            for test in REFT_TESTS:
                print(f"\n  {LABELS[kind]}  test {test}")
                for season, *_ in REFT_SEASONS:
                    for pick in ("under", "over"):
                        sel = [p for p in picks if p["kind"] == kind and p["test"] == test and p["pick"] == pick
                               and p["season"] == season and p["ref_n"] >= ref_min]
                        print(f"    {season} {pick:<6} {reft_row(sel)}")


def reft_by_league(picks):
    print("\n===== by league (both seasons and markets together, referee needs %d games) =====" % REFT_MINS[0])
    for code in REFT_LEAGUES:
        print(f"\n  {code}")
        for test in REFT_TESTS:
            print(f"    test {test:<14} {reft_row([p for p in picks if p['league'] == code and p['test'] == test])}")


def reft_run():
    print("Leagues tested:", ", ".join(REFT_LEAGUES))
    picks = []
    for code in REFT_LEAGUES:
        use_league_rules(code)
        for season, start, end in REFT_SEASONS:
            print(f"\n{code} {season}", flush=True)
            matches = load_season(code, start, end)
            for game in matches:
                prior = [m for m in matches if m["date"][:10] < game["date"][:10]]
                for p in reft_picks_for(game, prior):
                    picks.append(dict(p, season=season, league=code))
    return picks


def reft_text():
    """The referee test as text for the report. A failure here never loses the frozen report."""
    buf = io.StringIO()
    try:
        picks = reft_run()
        with contextlib.redirect_stdout(buf):
            print("Leagues tested:", ", ".join(REFT_LEAGUES))
            reft_report(picks)
            reft_by_league(picks)
    except Exception as e:
        buf.write(f"\n  referee test failed: {type(e).__name__}: {e}")
    return "\n\n===== REFEREE + PASSING FOULS TEST =====\n" + buf.getvalue()


def run_frozen():
    results, skipped, not_fetched = {}, [], 0
    lo, hi = FETCH_SLICE
    for idx, code in enumerate(LEAGUES):
        fetch = lo <= idx < hi
        for name, s0, s1, t0, t1, done in season_specs(code):
            path = _save_path(code, name)
            res = None
            if done and os.path.exists(path):
                with open(path, encoding="utf-8") as f:
                    res = json.load(f)
            elif fetch:
                print(f"\n  [{idx + 1}/{len(LEAGUES)}] {code} {name}", flush=True)
                try:
                    res = compute_season(code, name, s0, s1, t0, t1, done)
                except Exception as e:
                    print(f"    skipped: {type(e).__name__}: {e}")
                if res is None:
                    skipped.append(f"{code} {name}")
                    continue
                with open(path if done else path + ".partial", "w", encoding="utf-8") as f:
                    json.dump(res, f)
            elif not done and os.path.exists(path + ".partial"):
                with open(path + ".partial", encoding="utf-8") as f:     # season in progress, saved by an earlier batch
                    res = json.load(f)
            else:
                not_fetched += 1
                continue
            if res:
                results[(code, name)] = res
        if fetch and (idx - lo + 1) % 5 == 0:
            backup_cache()
    text = build_report(results, skipped, not_fetched)
    text += conv_report(results)
    text += foul_report(results)
    text += foul_compare(results)
    if lo == 0:                      # once, in the first batch only
        text += reft_text()
    print("\n" + text)
    folder = reports_folder()
    rp = os.path.join(folder, f"frozen_report_{TODAY.isoformat()}.txt")
    with open(rp, "w", encoding="utf-8") as f:
        f.write(text)
    print(f"\n  report saved to {rp}\n  picks saved to {save_csv(results)}")
    backup_cache()


run_frozen()
