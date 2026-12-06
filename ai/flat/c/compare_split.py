#!/usr/bin/env python3
"""Acceptance test of the split C build: umpinhole (engine/ + drv_pinhole.c) must give the same outcome bytes as the locked
reference build umflat, on every pin-hole run: runs 1, 2, 5 in full (with and without S1 pruning for series A),
plus random ranges of every run (default 24 ranges x 100k indices per run). Parallel over all CPUs.
usage: compare_split.py [ranges_per_run] [range_len]"""
import os, random, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, "..", "..", "testing", "pinhole"))
import pinhole
NR = int(sys.argv[1]) if len(sys.argv) > 1 else 24; RL = int(sys.argv[2]) if len(sys.argv) > 2 else 100000


class A: tmax, y0, lmax_b, no_s1_prune = 400, 64, 12, False


def job(cfg, lo, hi):
    a = subprocess.run([os.path.join(HERE, "umflat"), *cfg, "J", str(lo), str(hi)], capture_output=True, check=True).stdout
    b = subprocess.run([os.path.join(HERE, "umpinhole"), *cfg, "J", str(lo), str(hi)], capture_output=True, check=True).stdout
    return cfg, lo, hi, a == b and len(a) == hi - lo, sum(x != 255 for x in a)


jobs = []; rng = random.Random(1)
for run in pinhole.RUNS:
    for s1 in ((False, True) if pinhole.RUNS[run][0] == "A" else (True,)):
        A.no_s1_prune = not s1; p = pinhole.params(run, A); cfg = pinhole.cfg_args(p); tot = pinhole.raw_total(p)
        if run in (1, 2, 5):
            jobs += [(cfg, lo, min(tot, lo + 400000)) for lo in range(0, tot, 400000)]
        else:
            jobs += [(cfg, lo, lo + RL) for lo in (rng.randrange(tot - RL) for _ in range(NR))]
bad, n, sims = 0, 0, 0
with ThreadPoolExecutor(os.cpu_count()) as ex:
    for cfg, lo, hi, ok, ns in ex.map(lambda j: job(*j), jobs):
        n += hi - lo; sims += ns
        if not ok: bad += 1; print("DIFFERENT:", " ".join(cfg), lo, hi, flush=True)
print(f"{len(jobs)} ranges, {n:,} raw indices, {sims:,} simulated: " + ("ALL IDENTICAL" if not bad else f"{bad} RANGES DIFFER"))
sys.exit(1 if bad else 0)
