#!/usr/bin/env python3
"""lazyreport.py: summary of a lazyrun.py result directory.

  python3 lazyreport.py N DIR [--db ../shapes/cubic_force.sqlite3 --run N]

Reads DIR/states.txt (lines "c_0..c_{N-1} d_0..d_{N-1} t outcome gt", cell index in the 4x4x4 box, alphabet code), merges the
four mirror images (east<->west, north<->south) of a state into one orbit, and writes DIR/flying.txt (outcome 250 = flying machine, one
line per orbit: structure id in the sqlite "special" table format, gt).  With --db it checks that every flying orbit the index
search stored for that run (special.code = 250) is among them.
"""
import argparse, collections, os, sqlite3, sys, tomllib

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from lazyrun import table, TOML

CODES = tomllib.load(open(TOML, "rb"))["defaults"]["alphabet"]


def swap(c, a, b):
    return c[:-1] + b if c.endswith("_" + a) else (c[:-1] + a if c.endswith("_" + b) else c)


def image(blocks, t, ew, ns):
    out = []
    for i, (x, y, z, c) in enumerate(blocks):
        if ew: x, c = -x, swap(c, "e", "w")
        if ns: z, c = -z, swap(c, "n", "s")
        out.append((x, y, z, c, i == t))
    mn = [min(b[a] for b in out) for a in range(3)]
    o = sorted(((b[0] - mn[0]) + 4 * (b[1] - mn[1]) + 16 * (b[2] - mn[2]), b[3], b[4]) for b in out)
    return tuple(c for c, _, _ in o), tuple(n for _, n, _ in o), [x[2] for x in o].index(True)


def orbit_key(blocks, t, ns=True):
    """canonical image of a state under the east-west mirror and (ns=True) the north-south mirror. Fire / pulse starts: ns=False (the north-south mirror is not an engine symmetry for them)."""
    return min(image(blocks, t, e, n) for e in (0, 1) for n in ((0, 1) if ns else (0,)))


def struct_id(key):
    cells, names, t = key
    return ".".join(f"{c % 4}{c // 4 % 4}{c // 16}{n}" for c, n in zip(cells, names)) + f".T{t}"


def main():
    ap = argparse.ArgumentParser(); ap.add_argument("n", type=int); ap.add_argument("dir")
    ap.add_argument("--db"); ap.add_argument("--run", type=int)
    a = ap.parse_args(); N = a.n
    fl = {}; hist = collections.Counter()
    for l in open(os.path.join(a.dir, "states.txt")):
        v = list(map(int, l.split())); r, gt = v[2 * N + 1], v[2 * N + 2]; hist[r] += 1
        if r != 250: continue
        blocks = [(c % 4, c // 4 % 4, c // 16, CODES[d]) for c, d in zip(v[:N], v[N:2 * N])]
        fl[orbit_key(blocks, v[2 * N])] = gt
    with open(os.path.join(a.dir, "flying.txt"), "w") as f:
        for k in sorted(fl, key=lambda k: (fl[k], struct_id(k))): f.write(f"{fl[k]}\t{struct_id(k)}\n")
    print(f"N={N}: recorded states by outcome {dict(sorted(hist.items()))}")
    print(f"  flying orbits: {len(fl)}; by gt: {dict(sorted(collections.Counter(fl.values()).items()))}")
    if a.db:
        db = sqlite3.connect(f"file:{a.db}?mode=ro", uri=True); tab = table(N); D = set()
        for (idx,) in db.execute("select idx from special where run=? and code=250", (a.run or N,)):
            cells, codes, t = tab.decode(idx); D.add(orbit_key([((c % 4), (c // 4) % 4, c // 16, d) if isinstance(c, int) else (c[0], c[1], c[2], d) for c, d in zip(cells, codes)], t))
        print(f"  index DB run {a.run or N}: {len(D)} flying orbits, all found by the lazy search: {D <= set(fl)}, lazy-only: {len(set(fl) - D)}")


if __name__ == "__main__":
    main()
