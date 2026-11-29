# 1D row of +x pistons: tick-level check of the "rotating rear pusher" schedule.
# Rules (Myren busy-3 + resolver line geometry along +x): a piston fires at tick t only if free (not moved/fired
# in t-2..t-1), its line = contiguous blocks q+1..h-1 up to first air h, all free, length<=12; it stays put;
# pushed blocks move +1 and are busy 3 ticks. Ring of length Lr (infinite periodic row) or finite row + 'help'.
import sys
def run(cells, Lr, ticks, ring=True, help_rear=False):
    # cells: dict pos->busy_until (tick index until which busy, inclusive)
    pos = {p: -1 for p in cells}; disp = 0; helps = 0; fires = 0; pushed = 0
    ids = {p: i for i, p in enumerate(sorted(cells))}  # identity tracking
    for t in range(ticks):
        if t % 3: continue           # all acts in windows starting at t=0 mod 3
        occ = set(pos)
        def nxt(p): return (p + 1) % Lr if ring else p + 1
        # runs: rear block r with air behind; pusher = rear, line = r+1 .. up to air
        acts = []
        for r in sorted(occ):
            prv = (r - 1) % Lr if ring else r - 1
            if prv in occ: continue
            line = []; c = nxt(r)
            while c in occ: line.append(c); c = nxt(c)
            if not line: continue
            assert len(line) <= 12, ("push limit", t, r, len(line))
            assert pos[r] < t and all(pos[c] < t for c in line), "busy violation"
            acts.append((r, line))
        if not ring and help_rear:
            # rearmost block with air in front: stranded former pusher -> moved by an external (slime) help push
            r = min(occ)
            if nxt(r) not in occ and all(r not in a[1] for a in acts) and all(r != a[0] for a in acts):
                acts.append((None, [r])); helps += 1
        newpos = {}
        moved = set(c for a in acts for c in a[1])
        for p, b in pos.items():
            if p in moved: newpos[nxt(p)] = t + 2; disp += 1; pushed += 1
            else: newpos[p] = t + 2 if any(a[0] == p for a in acts) else b
        fires += sum(1 for a in acts if a[0] is not None)
        assert len(newpos) == len(pos)
        pos = newpos
    n = len(cells)
    return disp / ticks / n, fires, pushed, helps
if __name__ == "__main__":
    # periodic row: period 14 = [P + 12 blocks + air] -> infinite row
    for k in (1, 2, 4):
        Lr = 14 * k; cells = [i for i in range(Lr) if i % 14 != 13]
        print("ring periods", k, "speed", run(cells, Lr, 39 * 20, True))
    print("Myren 4/13 =", 4 / 13)
    for n_runs in (1, 2, 4, 8, 16, 64):
        cells = [i for i in range(14 * n_runs) if i % 14 != 13]
        print("finite row runs", n_runs, "C=", len(cells), "speed,fires,pushed,helps",
              run(cells, None, 39 * 40, False, True))
