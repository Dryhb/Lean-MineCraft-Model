#!/usr/bin/env python3
"""For each pinhole run in pinhole.sqlite3: pick a raw-index range holding ~N simulated towers (around the run's first
flying machine if it has one), compare umflat vs umbrute byte by byte (crosscheck.py), and time an optional older C
binary on the same range. usage: sample_runs.py [N=10000] [old_umflat_binary]"""
import json, os, pathlib, sqlite3, subprocess, sys, time
HERE = pathlib.Path(__file__).resolve().parent
DB = HERE.parents[1] / "testing/pinhole/pinhole.sqlite3"
N = int(sys.argv[1]) if len(sys.argv) > 1 else 10000
OLD = sys.argv[2] if len(sys.argv) > 2 else None

def cfg_of(p):
    return ["0" if p["series"] == "A" else "1", str(p["k"]), str(sum(1 << d for d in p["new"])), str(p["lmax"]),
            str(p["tmax"]), str(p["y0"]), "1" if p.get("s1", True) else "0"]

BIN = os.environ.get("UMFLAT_BIN", str(HERE / "umflat"))   # engine under test (the probe always uses the locked umflat)
MODE = os.environ.get("UMFLAT_MODE", "J")

def run_c(binary, cfg, lo, hi, mode="J"):
    t = time.time(); out = subprocess.run([binary, *cfg, mode, str(lo), str(hi)], capture_output=True, check=True).stdout
    return out, time.time() - t

db = sqlite3.connect(f"file:{DB}?mode=ro", uri=True)
bad = 0
for run, params, total in db.execute("SELECT run, params, raw_total FROM runs ORDER BY run").fetchall():
    p = json.loads(params); cfg = cfg_of(p)
    fly = db.execute("SELECT min(idx) FROM special WHERE run=? AND code=250", (run,)).fetchone()[0]
    lo = max(0, (fly if fly is not None else total // 2) - 2000)
    probe, _ = run_c(str(HERE / "umflat"), cfg, lo, min(total, lo + 400 * N))
    cnt, hi = 0, lo
    for i, v in enumerate(probe):
        cnt += v != 255
        if cnt >= N: hi = lo + i + 1; break
    else: hi = lo + len(probe)
    r = subprocess.run([sys.executable, str(HERE / "crosscheck.py"), *cfg, str(lo), str(hi)], capture_output=True, text=True)
    lines = r.stdout.splitlines()
    newb, tn = run_c(BIN, cfg, lo, hi, MODE)
    olds = ""
    if OLD:
        oldb, to = run_c(OLD, cfg, lo, hi)
        olds = f", old C {to:.2f}s (new x{to / tn:.2f})" + ("" if oldb == newb else " OLD!=NEW")
    fl = sum(1 for v in newb if v == 250)
    mism = [l for l in lines if "mismatches" in l][0].strip()
    bad += r.returncode != 0
    print(f"run {run} {p['series']} k={p['k']} [{lo},{hi}): {lines[0].split(': ', 1)[1]}; tested engine {tn:.2f}s{olds}; flying {fl}; {mism}", flush=True)
    for l in lines[4:]: print("   ", l)
print("CRITICAL: mismatches found" if bad else "all runs: 0 mismatches")
