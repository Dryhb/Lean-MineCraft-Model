#!/usr/bin/env python3
"""lit2start.py in.litematic out.txt: litematic -> engine start lines (x y z name k=v, coords from the min occupied corner).
gold_block / diamond_block -> sandstone (inert pushable conducting solids; same normalization as PL1_example/analysis).
Per-cell bit extraction (the test bench reader builds one big int: too slow on a 268x83x246 world); lines via tools/decode.py."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'testing', 'tools'))
import nbt, decode
root = nbt.load(sys.argv[1]); out = []
for reg in root['Regions'].values():
    ax, ay, az = (abs(reg['Size'][k]) for k in 'xyz')
    pal = reg['BlockStatePalette']; bits = max(2, (len(pal) - 1).bit_length()); M = (1 << bits) - 1
    L = [l & 0xFFFFFFFFFFFFFFFF for l in reg['BlockStates']]
    names = [(e['Name'][10:] if e['Name'].startswith('minecraft:') else e['Name'], dict(e.get('Properties', {}))) for e in pal]
    for i in range(ax * ay * az):
        o = i * bits; j, s = divmod(o, 64); v = L[j] >> s
        if s + bits > 64: v |= L[j + 1] << (64 - s)
        n, p = names[v & M]
        if n in ('air', 'cave_air', 'void_air'): continue
        if n in ('gold_block', 'diamond_block'): n = 'sandstone'
        out.append((i % ax, i // (ax * az), (i // ax) % az, n, p))
mn = [min(b[k] for b in out) for k in range(3)]
with open(sys.argv[2], 'w') as f:
    for x, y, z, n, p in out: f.write(decode.line(x - mn[0], y - mn[1], z - mn[2], n, p) + '\n')
print(len(out), 'blocks, min corner', mn)
