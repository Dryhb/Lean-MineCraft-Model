#!/usr/bin/env python3
"""Benchmark of pinhole.py --engine c (C engine + umbrute re-runs) against umbrute, one process each, same ranges.
For every run in pinhole.sqlite3: a raw-index range holding ~N simulated towers (around the first flying machine if any);
times umbrute (J), the bare C engine, and the C worker of pinhole.py with only the forced re-runs (notable results) and
with each --check-frac given; checks that every variant gives umbrute's bytes.
usage: bench_checks.py [N=30000] [frac ...]   (default fracs: 1e-4 2e-4 5e-4)"""
import json, pathlib, sqlite3, subprocess, sys, time
HERE = pathlib.Path(__file__).resolve().parent
PIN = HERE.parents[1] / "testing/pinhole"
sys.path.insert(0, str(PIN))
import pinhole  # noqa: E402

N = int(sys.argv[1]) if len(sys.argv) > 1 else 30000
FRACS = [float(x) for x in sys.argv[2:]] or [1e-4, 2e-4, 5e-4]
log = open(PIN / "pinhole.log", "ab")
db = sqlite3.connect(f"file:{PIN / 'pinhole.sqlite3'}?mode=ro", uri=True)
tot = {"lean": [0.0, 0], "c": [0.0, 0], "forced": [0.0, 0], **{f: [0.0, 0] for f in FRACS}}
for run, params, total in db.execute("SELECT run, params, raw_total FROM runs ORDER BY run").fetchall():
    p = json.loads(params)
    p["s1"] = p.get("s1", run >= 3)        # runs 1-2 were made before the S1 pruning existed
    cfg = pinhole.cfg_args(p)
    fly = db.execute("SELECT min(idx) FROM special WHERE run=? AND code=250", (run,)).fetchone()[0]
    lo = max(0, (fly if fly is not None else total // 2) - 2000)
    probe = subprocess.run([str(pinhole.CBIN), *cfg, "J", str(lo), str(min(total, lo + 400 * N))], capture_output=True).stdout
    cnt, hi = 0, lo + len(probe)
    for i, v in enumerate(probe):
        cnt += v != 255
        if cnt >= N: hi = lo + i + 1; break
    w = pinhole.Worker(p, log)
    t = time.time(); _, _, nsim, lb, _, _ = w.job_bytes(lo, hi); tl = time.time() - t
    w.close()
    t = time.time(); cb = subprocess.run([str(pinhole.CBIN), *cfg, "J", str(lo), str(hi)], capture_output=True).stdout; tc = time.time() - t
    row = [f"run {run} [{lo},{hi}) {nsim} sims: umbrute {nsim / tl:,.0f} att/s, C {nsim / tc:,.0f} att/s (x{tl / tc:.0f})"]
    tot["lean"][0] += tl; tot["lean"][1] += nsim; tot["c"][0] += tc; tot["c"][1] += nsim
    ok = cb == lb
    for f in ["forced"] + FRACS:
        cw = pinhole.CWorker(p, log, 0.0 if f == "forced" else f)
        cw.job_bytes(lo, lo + 1); cw.lean.job(lo, lo + 1)    # warm-up: numpy import, umbrute start-up
        t = time.time(); _, _, _, b, _, chk = cw.job_bytes(lo, hi); tf = time.time() - t
        cw.close()
        ok &= b == lb and not chk[2]
        tot[f][0] += tf; tot[f][1] += nsim
        row.append(f"{f if f == 'forced' else f'frac {f:g}'}: +{100 * (tf / tc - 1):.1f}% ({chk[0]} notable, {chk[1]} random)")
    print("; ".join(row) + ("" if ok else "   <<<< BYTES DIFFER FROM UMBRUTE (CRITICAL)"), flush=True)
c = tot["c"][0]
print(f"ALL RUNS: umbrute {tot['lean'][1] / tot['lean'][0]:,.0f} att/s, C {tot['c'][1] / c:,.0f} att/s (x{tot['lean'][0] / c:.1f}); "
      + "; ".join(f"{k if k == 'forced' else f'frac {k:g}'}: +{100 * (v[0] / c - 1):.1f}%" for k, v in tot.items() if k not in ("lean", "c")))
