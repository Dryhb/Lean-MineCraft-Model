#!/usr/bin/env python3
"""Checks of the shapes driver (drv_shapes.c / umshapes) against ai/testing/bruteforce/shapes.py:
1. decode: for random indices of every section, C (`S idx`) and Python (Table.state) give the same blocks and trigger;
2. Table.encode / tokens round trips;
3. positive control: the static, all-retracted phases of test case 44 (ticks 6, 15, 21; 8 blocks) with one update to each
   piston, encoded with the FULL budget {sl 2, rs 2, p 2, sp 2}: umshapes must say flying (250) where umcases --classify does;
4. the same with facings north/south + prune mixed_facing (two_way_44 type A): C/Python decode and prune flag agree, control flying.
usage: check_shapes.py [samples=400]"""
import json, os, random, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__)); BF = os.path.join(HERE, "..", "..", "testing", "bruteforce"); sys.path.insert(0, BF)
import shapes as S, problems
N = int(sys.argv[1]) if len(sys.argv) > 1 else 400
BLOCKS = {"sl": "slime_block", "rs": "redstone_block", "p": "piston", "sp": "sticky_piston"}
O, W = [-8, 56, -8], ["400", "-8", "56", "-8", "16", "16", "16"]
C = os.path.join(HERE, "umshapes")
tab = S.Table({"sl": 2, "rs": 2, "p": 2, "sp": 2}, BLOCKS)
print(f"full budget, 1 component, sizes up_to: {len(tab.secs)} sections, raw {tab.total:,}")
rng = random.Random(5); bad = 0
picks = [rng.randrange(tab.off[k], tab.off[k] + sec["size"]) for k, sec in enumerate(tab.secs)] + [rng.randrange(tab.total) for _ in range(N)]
for i in picks:
    out = subprocess.run([C, tab.path, *W, "S", str(i)], capture_output=True, text=True, check=True).stdout.splitlines()
    st, tr = tab.state(i, O)
    cc = [(tuple(map(int, l.split()[:3])), problems.parse_block(l.split()[3])) for l in out if not l.startswith("update")]
    py = [((x, y, z), problems.parse_block(b)) for x, y, z, b in st]
    up = [tuple(map(int, l.split()[1:])) for l in out if l.startswith("update")]
    ok = cc == py and (up[0] if up else None) == tr
    bl = [(x - O[0], y - O[1], z - O[2], code, f) for ((x, y, z), _), code, f in zip(py, tab.decode(i)[1], tab.decode(i)[2])]
    ok &= tab.encode(bl, None if tr is None else tuple(tr[j] - O[j] for j in range(3))) == i and tab.from_tokens(tab.tokens(i)) == i
    bad += not ok
print(f"1-2. decode C == Python, encode/tokens round trip: {len(picks)} indices, {bad} failures")
t = json.load(open(os.path.join(HERE, "..", "..", "testing", "cases", "44", "trace.json")))["ticks"]
inv = {v: k for k, v in BLOCKS.items()}; res = []; fail = 0
for tk in (6, 15, 21):
    bl = []
    for x, y, z, s in t[tk]["blocks"]:
        n, pr = problems.parse_block(s); bl.append((x, y, z, inv[n], pr.get("facing")))
    if tk == 6: bl6 = bl
    for x, y, z, code, f in bl:
        if code in ("p", "sp"):
            i = tab.encode(bl, (x, y, z)); b = subprocess.run([C, tab.path, *W, "J", str(i), str(i + 1)], capture_output=True, check=True).stdout[0]
            res.append(f"t{tk}:{code}@{x}{y}{z}={b}"); fail += tk == 6 and b != 250
print("3. positive control (44 phases -> umshapes byte):", " ".join(res))
# 4. north/south facings + prune mixed_facing (two_way_44 type A): decode, prune flag C == Python, positive control again
ns = S.Table({"sl": 2, "rs": 2, "p": 2, "sp": 2}, BLOCKS, facings=["north", "south"], mixed=True); bad4 = 0; npr = 0
for i in [rng.randrange(ns.total) for _ in range(N)]:
    b = subprocess.run([C, ns.path, *W, "J", str(i), str(i + 1)], capture_output=True, check=True).stdout[0]
    out = subprocess.run([C, ns.path, *W, "S", str(i)], capture_output=True, text=True, check=True).stdout.splitlines()
    st, tr = ns.state(i, O); npr += ns.pruned(i)
    bad4 += ((b == 255) != ns.pruned(i)) or [problems.parse_block(l.split()[3]) for l in out if not l.startswith("update")] != [problems.parse_block(x[3]) for x in st]
res4 = []
for x, y, z, code, f in bl6:
    if code in ("p", "sp"):
        i = ns.encode(bl6, (x, y, z)); res4.append(subprocess.run([C, ns.path, *W, "J", str(i), str(i + 1)], capture_output=True, check=True).stdout[0])
fail |= any(b != 250 for b in res4)
print(f"4. facings north/south + mixed_facing: raw {ns.total:,} ({tab.total / ns.total:.0f}x fewer), {N} indices: {bad4} failures "
      f"({npr} pruned); 44 tick-6 phase -> {res4}")
bad += bad4
print("ALL OK" if not bad and not fail else "FAILED"); sys.exit(1 if bad or fail else 0)
