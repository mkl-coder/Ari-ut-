"""
ARI-UT SHOTS + FOULS - match TOTAL over / under, built on the Goal Intensity Index
===================================================================================
Run with no arguments:   python ari_ut_shots_fouls.py
Offline test:            python ari_ut_shots_fouls.py --selftest

Same formula as the goals system (no xG gate), once for SHOTS and once for FOULS:

    I_total = 100 + 10 (SF_A + SF_B) + 20 (Vs_A + Vs_B) - 5 (CF_A + CF_B) - 15 (Vc_A + Vc_B)
    I_total <  70  -> total UNDER      70 to 129 -> skip      I_total >= 130 -> total OVER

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

Blocks (same as goals): an OVER is blocked if either team has SF < 0, CF > 0, Vs < 0 or Vc > 0.
An UNDER is blocked if either team has SF > 0, CF < 0, Vs > 0 or Vc < 0.

Lines: from the league's own match totals. OVER line = the high point of the low third
(rounded down to x.5). UNDER line = the high point of the middle third (rounded up to x.5).

Data: ESPN only (free, no credits). This file is self-contained. The first run for a league
walks back day by day and fetches each finished match once (a few minutes); after that it
only fetches new days. Matches are cached in an 'espn_cache' folder next to this file.
Referee and player unavailability are checked by hand.
"""

import os
import sys
import math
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

KINDS = ("shots", "fouls")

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

try:
    HERE = os.path.dirname(os.path.abspath(__file__))
except NameError:                      # some runners do not define __file__
    HERE = os.getcwd()

CACHE_DIR = os.path.join(HERE, "espn_cache")

PAUSE_SECS = 0.6

CACHE_VERSION = 2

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
    return {"v": CACHE_VERSION, "teams": teams, "players": parse_players(js)}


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
    return out


def build_rows(matches):
    """{team: [row, ...]} newest first. Row: venue, and for each kind (produced, allowed)."""
    rows = {}
    for m in sorted(matches, key=lambda x: x["date"], reverse=True):
        for side, other, venue in (("home", "away", "H"), ("away", "home", "A")):
            i, j = (0, 1) if side == "home" else (1, 0)
            rows.setdefault(m[side], []).append({
                "date": m["date"], "venue": venue, "opp": m[other],
                "shots": (m["shots"][i], m["shots"][j]),
                "fouls": (m["fouls"][i], m["fouls"][j])})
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
                    sel = [r[kind][idx] for r in team_rows if scope == "all" or r["venue"] == scope]
                    if len(sel) >= need:
                        avgs.append(mean(sel))
                out[kind][d][scope] = cuts(avgs) if len(avgs) >= 6 else None
    return out


def match_lines(matches):
    """Over / under line per kind from the league's own match totals."""
    out = {}
    for kind in KINDS:
        totals = [m[kind][0] + m[kind][1] for m in matches]
        if len(totals) < 20:
            out[kind] = None
            continue
        lo, hi = cuts(totals)
        out[kind] = {"over": half_down(lo), "under": half_up(hi), "low_top": lo, "mid_top": hi,
                     "min": min(totals), "max": max(totals)}
    return out


def team_vars(team_rows, venue, ct, kind):
    """SF / CF / Vs / Vc and the averages behind them. None when the team has too few matches."""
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
    return "under" if i < I_LOW else "over" if i >= I_HIGH else "skip"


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


def total_check(h, a):
    """-> {'i', 'zone', 'pick' ('over'/'under'/None), 'note'}"""
    if h is None or a is None:
        return {"i": None, "zone": "n/a", "pick": None,
                "note": "a team has too few matches or no league cut-offs: no index"}
    i = intensity(h, a)
    z = zone(i)
    out = {"i": i, "zone": z, "pick": None, "note": ""}
    if z == "skip":
        out["note"] = "neutral zone (70 to 129): skip"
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
    for kind in KINDS:
        ln = lines.get(kind)
        if ln:
            print(f"  {kind.upper():<6} match totals: low third up to {ln['low_top']:.1f}, "
                  f"middle third up to {ln['mid_top']:.1f}   ->   OVER {ln['over']}  /  UNDER {ln['under']}")
        else:
            print(f"  {kind.upper():<6} not enough matches yet for lines")


def fixture_report(fx, rows, ct, lines):
    """-> (text lines, qualifies). qualifies is True when shots or fouls gives a PICK."""
    out = [f"\n  {fx['date'][:10]} {fx['date'][11:16]}   {fx['home']} v {fx['away']}"]
    hr, ar = rows.get(fx["home"]), rows.get(fx["away"])
    if not hr or not ar:
        out.append("    no history for one of the teams")
        return out, False
    qualifies = False
    for kind in KINDS:
        h = team_vars(hr, "H", ct, kind)
        a = team_vars(ar, "A", ct, kind)
        res = total_check(h, a)
        ln = lines.get(kind)
        if res["pick"] and ln:
            head = f"PICK {res['pick'].upper()} {ln[res['pick']]}"
        elif res["pick"]:
            head = f"PICK {res['pick'].upper()} (no line yet)"
        else:
            head = "no pick"
        qualifies = qualifies or bool(res["pick"])
        rng = lines.get(kind)
        if rng:
            out.append(f"    {kind.upper():<6} league totals: LOW {rng['min']:.0f} to {rng['low_top']:.1f}"
                       f"  |  MID {rng['low_top']:.1f} to {rng['mid_top']:.1f}"
                       f"  |  HIGH {rng['mid_top']:.1f} to {rng['max']:.0f}")
        out.append(f"    {kind.upper():<6} I {res['i']}   {res['zone']} zone   {head}"
                   + (f"   [{res['note']}]" if res["note"] and not res["pick"] else ""))
        for name, v, side in ((fx["home"], h, "H"), (fx["away"], a, "A")):
            if v is None:
                out.append(f"      {side} {name[:22]:<23}no index")
                continue
            out.append(f"      {side} {name[:22]:<23}SF {_sg(v['SF'])}  Vs {_sg(v['Vs'])}  CF {_sg(v['CF'])}  Vc {_sg(v['Vc'])}"
                       f"   last5 {_fmt(v['form_for'])}/{_fmt(v['form_against'])}"
                       f"   venue {_fmt(v['venue_for'])}/{_fmt(v['venue_against'])} ({v['n_venue']} games)")
    return out, qualifies


def print_fixture(fx, rows, ct, lines):
    out, qualifies = fixture_report(fx, rows, ct, lines)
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
    """sections: [(league code, header lines, [fixture line blocks], status, fixtures checked)].
    The file always lists every league with its status; fixture detail only for qualifying fixtures."""
    total = sum(len(sec[2]) for sec in sections)
    out = [f"ARI-UT SHOTS + FOULS - qualifying forecasts only   ({_today().isoformat()})",
           f"{total} qualifying fixtures in {len(sections)} leagues",
           "Variables per team (-1, 0 or +1): SF = shots/fouls it makes, last 5 | CF = shots/fouls it concedes, last 5",
           "  Vs = makes, home or away venue only | Vc = concedes, home or away venue only | last5 and venue = for/against averages",
           "Referee and player unavailability: check by hand.",
           "\nLEAGUE SUMMARY"]
    for code, head, blocks, status, n_fx in sections:
        if status == "ok":
            out.append(f"  {code:<16} {n_fx} fixtures checked, {len(blocks)} qualifying")
        else:
            out.append(f"  {code:<16} {status}")
    for code, head, blocks, status, n_fx in sections:
        if status != "ok":
            continue
        out.append(f"\n=== {code} ===")
        out += head
        if not blocks:
            out.append("  no qualifying picks")
        for blk in blocks:
            out += blk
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
    print("\n  Done. Referee and player unavailability: check by hand.")


def _run_leagues(sections):
    for lg in RUN_LEAGUES:
        code = resolve_code(lg)
        use_league_rules(code)
        try:
            print(f"\n  {code}: loading history (saved days and matches are instant; only new ones are fetched)")
            matches, gaps = load_matches(code)
            if len(matches) < 30:
                print(f"  only {len(matches)} usable matches for {code}; too few for cut-offs")
                sections.append((code, [], [], f"NOT RUN: only {len(matches)} usable matches (needs 30)", 0))
                continue
            rows = build_rows(matches)
            ct = league_cuts(rows)
            lines = match_lines(matches)
            print_league(code, matches, gaps, lines, ct)
            fixtures = load_upcoming(code)
            if not fixtures:
                print(f"\n  no upcoming fixtures in the next {DAYS_AHEAD} days")
            head = [f"  {len(matches)} finished matches with shots and fouls"]
            for kind in KINDS:
                ln = lines.get(kind)
                if ln:
                    head.append(f"  {kind.upper()} lines: OVER {ln['over']} / UNDER {ln['under']}")
            blocks = []
            for fx in fixtures:
                out, qualifies = print_fixture(fx, rows, ct, lines)
                if qualifies:
                    blocks.append(out)
            sections.append((code, head, blocks, "ok", len(fixtures)))
        except (ValueError, ConnectionError) as e:
            print(f"\n  Could not finish {code}: {e}")
            sections.append((code, [], [], f"NOT RUN: {e}", 0))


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
    check("zones", zone(60) == "under" and zone(100) == "skip" and zone(130) == "over" and zone(129) == "skip")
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
                           "shots": (hs, as_), "fouls": (hf, af)})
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

    print("\n  ALL PASS" if ok else "\n  SOME CHECKS FAILED")
    return ok


if __name__ == "__main__":
    if "--selftest" in sys.argv:
        sys.exit(0 if selftest() else 1)
    run_all()
