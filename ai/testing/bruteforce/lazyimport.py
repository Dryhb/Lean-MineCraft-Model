"""lazyimport.py: store the result of a lazyrun.py search in a results db (schema of pinhole.py / bfdriver.py: runs, special) so BF results,
BF manage and BF post analysis can use it. Called by lazyrun.py at the end of a search started with --db.

One `runs` row (raw_total = the index space of the run, hist = outcome counts of the states that pass the prunes, sim = states passing the prunes,
busy_ms / wall = this search) and one `special` row per flying machine (code 250), ONE PER MIRROR ORBIT (east-west and north-south mirror for update roots; east-west only for fire roots: the north-south mirror is not an engine symmetry for fire starts);
tower = lazyreport.struct_id, idx = the cube index of that tower, info = "p=<period> v=dx,dy,dz" computed with the post-analysis runner umpost
(for the trigger of the run: the block update of the piston / the fire of the observer). t0 is not computed. Rerunning a run replaces its rows."""
import json, os, sqlite3, subprocess, sys, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, "..", "tools"))
import cube, problems
from lazyreport import orbit_key, struct_id, CODES

SCHEMA = ["CREATE TABLE IF NOT EXISTS runs(run INTEGER PRIMARY KEY, params TEXT, raw_total INTEGER, done_raw INTEGER DEFAULT 0, sim INTEGER DEFAULT 0, busy_ms INTEGER DEFAULT 0, wall REAL DEFAULT 0, hist TEXT DEFAULT '{}')",
          "CREATE TABLE IF NOT EXISTS chunks(run INTEGER, lo INTEGER, hi INTEGER, data BLOB, PRIMARY KEY(run, lo)) WITHOUT ROWID",
          "CREATE TABLE IF NOT EXISTS special(run INTEGER, idx INTEGER, tower TEXT, code INTEGER, gt INTEGER, info TEXT, PRIMARY KEY(run, idx))",
          "CREATE TABLE IF NOT EXISTS ccheck(run INTEGER PRIMARY KEY, forced INTEGER DEFAULT 0, sampled INTEGER DEFAULT 0, mismatches INTEGER DEFAULT 0)",
          "CREATE TABLE IF NOT EXISTS cmismatch(run INTEGER, idx INTEGER, c_code INTEGER, lean_code INTEGER, PRIMARY KEY(run, idx))",
          "CREATE TABLE IF NOT EXISTS traces(run INTEGER, idx INTEGER, data BLOB, PRIMARY KEY(run, idx))"]
UMPOST = os.path.join(HERE, "..", "..", "flat", "c", "umpost")


def periods(prob, run, keys, fire):
    """{key: 'p=.. v=..'} of the flying orbits: umpost on each block set, the trigger entry of the run's kind at the trigger cell."""
    c = prob.runs[run]; w = c.get("world") or {}; tab = cube.table_of(c); out = {}
    ws = list(w.get("size", [16, 16, 16])); wo = [c["origin"][i] + list(w.get("at", [-8, -8, -8]))[i] for i in range(3)]
    keys = list(keys); kind = "f" if fire else "u"
    for i in range(0, len(keys), 64):
        part = keys[i:i + 64]; lines = []
        for cells, names, t in part:
            lines.append(f"{len(cells)} " + " ".join(f"{cc % 4} {cc // 4 % 4} {cc // 16} {cube.pack(tab.blocks[n])}" for cc, n in zip(cells, names)))
        r = subprocess.run([UMPOST, str(c["win"]["tmax"]), *map(str, wo), *map(str, ws)], input="\n".join(lines) + "\n", capture_output=True, text=True)
        for (cells, names, t), l in zip(part, r.stdout.splitlines()):
            f = l.split(); tc = cells[t]; tc = (tc % 4, tc // 4 % 4, tc // 16); out[(cells, names, t)] = "p=?"
            for j in range(int(f[1]) if len(f) > 1 else 0):
                q = f[2 + 9 * j: 11 + 9 * j]
                if q[0] == kind and (int(q[1]), int(q[2]), int(q[3])) == tc: out[(cells, names, t)] = f"p={q[4]} v={q[5]},{q[6]},{q[7]}"; break
    return out


def store(db, prob, run, states, stats, fire, partial=None):
    """states: lines of lazyrun's states.txt; stats: its stats dict (runs, pass, outcome_hist, cpu_s, wall_s). -> number of flying orbits stored.
    partial = fraction done (0..1) of an unfinished / stopped search: stored as such (done_raw = fraction of the index space, label PARTIAL); the next full run replaces it."""
    c = prob.runs[run]; N = int(c["geometry"]["count"]); tab = cube.table_of(c); fl = {}
    for l in states:
        v = list(map(int, l.split()))
        if v[2 * N + 1] != 250: continue
        fl[orbit_key([(cc % 4, cc // 4 % 4, cc // 16, CODES[d]) for cc, d in zip(v[:N], v[N:2 * N])], v[2 * N], ns=not fire)] = v[2 * N + 2]
    info = periods(prob, run, fl, fire)
    con = sqlite3.connect(db, timeout=60)
    try:
        with con:
            for s in SCHEMA: con.execute(s)
            for t in ("chunks", "special", "traces", "ccheck", "cmismatch", "runs"): con.execute(f"DELETE FROM {t} WHERE run=?", (run,))
            cover = "whole space covered" if partial is None else f"PARTIAL (stopped / still running, ~{100 * partial:.1f}% of the expected engine runs, flying machines found so far)"
            note = (f"lazy search, {'observer-fire' if fire else 'piston-update'} roots, {stats['runs']:.4g} engine runs, {cover}; only flying machines (one per mirror orbit; fire roots: east-west mirror only) stored; "
                    "hist = outcome counts of the states that pass the prunes; " + time.strftime("%Y-%m-%d %H:%M"))
            params = {"run_hash": problems.run_hash(c), "engine": "umcube-lazy", "worker": "lazyrun.py", "version": "", "driver": "script", "k": len(c["alphabet"]), "lmax": None,
                      "tmax": c["win"]["tmax"], "y0": c["origin"][1], "config": c, "id": run, "label_note": note}
            con.execute("INSERT INTO runs(run, params, raw_total, done_raw, sim, busy_ms, wall, hist) VALUES (?,?,?,?,?,?,?,?)",
                        (run, json.dumps(params), tab.total, tab.total if partial is None else int(tab.total * partial), int(stats["pass"]), int(1000 * stats["cpu_s"]), stats["wall_s"], json.dumps(stats["outcome_hist"])))
            for k in fl:
                sid = struct_id(k); idx = tab.from_tokens(sid.split("."))
                con.execute("INSERT OR REPLACE INTO special(run, idx, tower, code, gt, info) VALUES (?,?,?,?,?,?)", (run, idx, sid, 250, -1, info[k] + " (lazy search; t0 not computed)"))
        con.execute("PRAGMA wal_checkpoint(TRUNCATE)")
    finally: con.close()
    return len(fl)
