#!/usr/bin/env python3
"""Cross-check umflat (C prototype; env UMFLAT_BIN / UMFLAT_MODE pick another engine build) against umbrute (Lean) on the same raw-index range: outcome bytes must be equal.
usage: crosscheck.py series k newmask lmax tmax y0 s1 lo hi
Prints timings of both and the first mismatches."""
import os, subprocess, sys, time, pathlib

HERE = pathlib.Path(__file__).resolve().parent
LEAN = HERE.parents[1] / "lean"
UMBRUTE = LEAN / ".lake/build/bin/umbrute"
UMFLAT = pathlib.Path(os.environ.get("UMFLAT_BIN", HERE / "umflat"))   # engine under test
MODE = os.environ.get("UMFLAT_MODE", "J")                               # J = the pin-hole batch protocol


def lean_bytes(cfg, lo, hi):
    t = time.time()
    p = subprocess.run([str(UMBRUTE), *cfg], input=f"J {lo} {hi}\nQ\n", capture_output=True, text=True, cwd=LEAN, check=True)
    r = [l for l in p.stdout.splitlines() if l.startswith("R ")][0].split()
    out = bytearray()
    for tok in r[5:]:
        v, _, n = tok.partition("x")
        out += bytes([int(v, 16)]) * (int(n) if n else 1)
    return bytes(out), time.time() - t, int(r[4])


def main():
    cfg, lo, hi = sys.argv[1:8], int(sys.argv[8]), int(sys.argv[9])
    t = time.time()
    p = subprocess.run([str(UMFLAT), *cfg, MODE, str(lo), str(hi)], capture_output=True, check=True)
    tc = time.time() - t
    cb = p.stdout
    lb, tl, nsim = lean_bytes(cfg, lo, hi)
    assert len(cb) == len(lb) == hi - lo, (len(cb), len(lb))
    bad = [i for i in range(hi - lo) if cb[i] != lb[i]]
    hist = {}
    for v in lb: hist[v] = hist.get(v, 0) + 1
    print(f"range {lo}..{hi}: {nsim} simulated, lean {tl:.2f}s, C {tc:.2f}s, speedup x{tl / max(tc, 1e-9):.1f}")
    print("  " + p.stderr.decode().strip())
    print(f"  outcome histogram (lean): {dict(sorted(hist.items()))}")
    print(f"  mismatches: {len(bad)}")
    for i in bad[:20]:
        print(f"    idx {lo + i}: lean {lb[i]} C {cb[i]}")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
