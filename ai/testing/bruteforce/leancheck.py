#!/usr/bin/env python3
"""Lean-oracle check of the flagged flying machines of a results db (code 250 rows of the `special` table).
Every row is replayed with `umtest` (the Lean model) for 220 ticks (400 if it needs more) and judged from the trace by the test bench's period finder
(tools/speed.py): FLYING only if a period with a non-zero displacement repeats >= 3 times at the end of the trace (the C engine's cycle test accepts
the first repeated snapshot, which can be a false cycle: see ai/flat/README.md). The row is updated in place:
  flying  : info = "p=P t0=T v=x,y,z zt=0 (Lean umtest: C cycles, from tick T; C engine said ...)"   (code 250 stays)
  other   : code = 251 loop in place / dead gt (<= 239) / 252 undecided / 253 out of scope, info says why (the C claim is kept in the text)
usage: leancheck.py problem.toml [--runs 5,6,7] [--workers N] [--limit K] [--dry]   (one umtest process per row, nice 10)"""
import argparse, json, os, re, sqlite3, subprocess, sys, tempfile, shutil
from concurrent.futures import ProcessPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__)); TESTING = os.path.dirname(HERE)
sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(TESTING, "tools"))
import problems, resultstab, speed

MIN_CYCLES = 3


def check(args):
    """-> (run, idx, verdict dict)"""
    pp, run, idx = args
    prob = problems.load(pp); cfg = prob.state_cfg(run, idx)
    blocks, tl = problems.world(cfg, prob.state(run, idx))
    d = tempfile.mkdtemp(prefix="leancheck_")
    try:
        resultstab.world_files(d, blocks, tl); tr = os.path.join(d, "trace.json"); out = None
        for ticks in (220, 400):
            r = subprocess.run(["nice", "-n", "10", str(resultstab.UMTEST), *(os.path.join(d, f) for f in ("start.txt", "trigger.txt", "end.txt")), str(ticks), tr],
                               cwd=str(resultstab.UMTEST.parents[3]), capture_output=True, text=True, timeout=1800)
            if not os.path.exists(tr): return run, idx, {"kind": "error", "why": (r.stdout + r.stderr)[-200:]}
            runs = [json.loads(l[4:]) for l in r.stdout.splitlines() if l.startswith("RUN ")]
            oos = next((x["oos"] for x in runs if x.get("oos")), None)
            if oos: return run, idx, {"kind": "oos", "why": str(oos)[:120]}
            sp = speed.speed(json.load(open(tr)))
            out = {"kind": "undecided", "ticks": ticks}
            if "period" in sp:
                p, st, v, cy = sp["period"], sp["start"], list(sp["pdisp"]), sp["cycles"]
                if any(v): out = {"kind": "flying", "p": p, "t0": st, "v": v, "cycles": cy, "ticks": ticks}
                elif p == 1: out = {"kind": "dead", "t0": st}
                else: out = {"kind": "loop", "p": p, "t0": st}
            if not (out["kind"] == "flying" and out["cycles"] < MIN_CYCLES): break
        return run, idx, out
    finally: shutil.rmtree(d, True)


def main():
    ap = argparse.ArgumentParser(); ap.add_argument("problem"); ap.add_argument("--runs", default="5,6,7"); ap.add_argument("--workers", type=int, default=11)
    ap.add_argument("--limit", type=int, default=0); ap.add_argument("--dry", action="store_true"); a = ap.parse_args()
    prob = problems.load(a.problem); con = sqlite3.connect(prob.db, timeout=60)
    runs = [int(x) for x in a.runs.split(",")]
    rows = con.execute(f"SELECT run, idx, tower, info FROM special WHERE code=250 AND run IN ({','.join('?' * len(runs))}) ORDER BY run, idx", runs).fetchall()
    if a.limit: rows = rows[:a.limit]
    print(f"{len(rows)} flagged flying machines", flush=True); res = {}
    with ProcessPoolExecutor(a.workers) as ex:
        for n, (run, idx, v) in enumerate(ex.map(check, [(a.problem, r[0], r[1]) for r in rows], chunksize=4), 1):
            res[(run, idx)] = v
            if n % 100 == 0: print(f"  {n}/{len(rows)}", flush=True)
    tally = {}
    upd = []
    for run, idx, tower, info in rows:
        v = res[(run, idx)]; m = re.search(r"p=(\S+)(?: v=(\S+))?", info); claim = m.group(0) if m else info[:40]
        key = v["kind"]; code, gt, text = 250, -1, ""
        if key == "flying":
            c_ok = bool(m) and m.group(1) == str(v["p"]) and (m.group(2) is None or m.group(2) == ",".join(map(str, v["v"])))
            text = f"p={v['p']} t0={v['t0']} v={','.join(map(str, v['v']))} zt=0 (Lean umtest: {v['cycles']} cycles from tick {v['t0']}, {v['ticks']} ticks" + ("" if c_ok else f"; C engine said {claim}") + ")"
            gt = v["t0"]; key = "flying (C period/displacement confirmed)" if c_ok else "flying (C period/displacement differ)"
        else:
            text = f"NOT flying in the Lean model: {key}" + (f" p={v['p']}" if "p" in v else "") + (f" from tick {v['t0']}" if "t0" in v else "") + (f" ({v['why']})" if "why" in v else "") + f"; C engine said {claim}"
            code = {"loop": 251, "undecided": 252, "oos": 253, "error": 253}.get(v["kind"], min(v.get("t0", 0), 239)); gt = v.get("t0", -1)
        tally[(run, key)] = tally.get((run, key), 0) + 1; upd.append((code, gt, text, run, idx))
    for k in sorted(tally): print(k, tally[k])
    if not a.dry:
        with con: con.executemany("UPDATE special SET code=?, gt=?, info=? WHERE run=? AND idx=?", upd)
        print("database updated")


if __name__ == "__main__": main()
