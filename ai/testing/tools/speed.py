"""speed.py <trace.json>: machine speed from a trace (block set up to translation)."""
import sys, json
FAST = 80 / 13   # proved max speed, b/s (12/13 * 20/3)
def norm(bl):
    if not bl: return (0, 0, 0), frozenset()
    lo = tuple(min(b[i] for b in bl) for i in range(3))
    return lo, frozenset((b[0] - lo[0], b[1] - lo[1], b[2] - lo[2], b[3]) for b in bl)
def vote(a, b):
    """best translation a->b by pair voting on equal states: (d, overlap)."""
    from collections import Counter
    c = Counter(); by = {}
    for x in b: by.setdefault(x[3], []).append(x)
    for x in a:
        for y in by.get(x[3], ()): c[(y[0] - x[0], y[1] - x[1], y[2] - x[2])] += 1
    return c.most_common(1)[0] if c else ((0, 0, 0), 0)
def match_period(m):
    """smallest p such that the matching ticks repeat with period p (e.g. [1,10,11,20,21] -> 10), needs 2 repeats."""
    S = set(m)
    for p in range(1, (max(m) - min(m)) // 2 + 1 if m else 0):
        if all(a + p in S for a in m if a + p <= max(m)) and all(a - p in S for a in m if a - p >= min(m)): return p
    return None
def period(N):
    """smallest period p after a start-up transient: from tick `start` on, tick k+p == tick k translated by one constant d.
    Needs >= 2 full periods of evidence. -> (p, start, d, cycles) or None."""
    sub = lambda a, b: tuple(x - y for x, y in zip(a, b)); n = len(N)
    for p in range(1, n // 2):
        k = n - 1 - p; d = None
        while k >= 0 and N[k + p][1] == N[k][1] and (d is None or sub(N[k + p][0], N[k][0]) == d):
            d = sub(N[k + p][0], N[k][0]); k -= 1
        start = k + 1
        if d is not None and n - 1 - start >= 2 * p: return p, start, d, (n - 1 - start) / p
    return None
def near_periods(t, top=3):
    """no exact period: closest approximate repeats = [(p, d, differing blocks)] best first. Compares the last tick with tick
    n-1-p under the best translation d (`vote`); differing = blocks of either tick left unmatched."""
    T = t['ticks']; n = len(T); last = norm(T[-1]['blocks'])[1]
    cheap = sorted((len(norm(T[n - 1 - p]['blocks'])[1] ^ last), p) for p in range(1, n // 2 + 1))[:top]   # cheap ranking (bounding-box alignment), then exact `vote` for the best few
    out = []
    for _, p in cheap:
        a, b = T[n - 1 - p]['blocks'], T[n - 1]['blocks']; d, ov = vote(a, b); out.append((len(a) + len(b) - 2 * ov, p, d))
    return [(p, d, diff) for diff, p, d in sorted(out)]
def tail_period(t):
    """fallback when `period` lacks 2 full periods of evidence: the last tick exactly repeats an earlier one under a translation d
    (best `vote`), i.e. >= 1 full period seen. -> (p, start, d, cycles) like `period`, or None."""
    r = near_periods(t, 1)
    if not r or r[0][2]: return None
    p, d, _ = r[0]; T = t['ticks']; n = len(T)
    if not (any(d) or p > 1): return None
    fz = lambda bl, dx=0, dy=0, dz=0: frozenset((b[0] + dx, b[1] + dy, b[2] + dz, b[3]) for b in bl); k = n - 1 - p
    while k >= 0 and fz(T[k]['blocks'], *d) == fz(T[k + p]['blocks']): k -= 1
    return p, k + 1, d, (n - 1 - (k + 1)) / p
def speed(t):
    """-> dict. first match: ticks/disp/bpt/bps/overlap (start vs first matching tick); match_period;
    periodic motion: period/start/pdisp/pbpt/pbps/cycles, ratio = pbps / (80/13 b/s)."""
    N = [norm(f['blocks']) for f in t['ticks']]; o = {}
    m = t.get('match_ticks') or []
    if m and m[0] < len(N):
        a, b = t['ticks'][0]['blocks'], t['ticks'][m[0]]['blocks']; d, ov = vote(a, b); L = sum(map(abs, d))
        o.update(ticks=m[0], disp=d, bpt=L / m[0], bps=20 * L / m[0], overlap='%d/%d' % (ov, max(len(a), len(b))))
        mp = match_period(m)
        if mp: o['match_period'] = mp
    r = period(N) or tail_period(t)
    if r:
        p, st, d, cy = r; L = sum(map(abs, d))
        o.update(period=p, start=st, pdisp=d, pbpt=L / p, pbps=20 * L / p, cycles=round(cy, 1), ratio=20 * L / p / FAST)
    return o
if __name__ == '__main__': print(speed(json.load(open(sys.argv[1]))))
