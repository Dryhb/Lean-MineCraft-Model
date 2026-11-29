# print steady-state configurations of the finite row under the greedy rule
import row
cells = [i for i in range(14 * 3) if i % 14 != 13]
orig = row.run
pos = None
def show(cells, ticks):
    occ = set(cells)
    import itertools
    for t in range(0, ticks, 3):
        acts = []
        for r in sorted(occ):
            if r - 1 in occ: continue
            line = []; c = r + 1
            while c in occ: line.append(c); c += 1
            if line: acts.append((r, line))
        r = min(occ)
        if r + 1 not in occ and all(r != a[0] for a in acts): acts.append((None, [r]))
        moved = set(c for a in acts for c in a[1])
        occ = set(p + 1 if p in moved else p for p in occ)
        if t >= ticks - 30:
            m = min(occ); print(t, ''.join('#' if m + i in occ else '.' for i in range(max(occ) - m + 1)))
show(cells, 3000)
