# Like rowopt.py but the rear help is an engine-faithful drag: block 0 is dragged (+x) together with its whole
# forward contiguous run (<=12), allowed only if no pusher fires inside that run. Window-synchronous.
import sys, itertools
from rowopt import runs_of
def succ(g, gmax):
    n = len(g) + 1; rs = runs_of(g); out = {}
    choices = []
    for (a, b) in rs:
        opts = [None] + [i for i in range(a, b) if b - i <= 12]
        choices.append(opts)
    for ch in itertools.product(*choices):
        moved = [False] * n
        for (a, b), i in zip(rs, ch):
            if i is not None:
                for j in range(i + 1, b + 1): moved[j] = True
        opts = [None]
        a0, b0 = rs[0]
        if ch[0] is None and b0 - a0 + 1 <= 12: opts.append((a0, b0))
        for h in opts:
            mv = moved[:]
            if h:
                for j in range(h[0], h[1] + 1): mv[j] = True
            ng = list(g)
            for j in range(n - 1): ng[j] += (1 if mv[j + 1] else 0) - (1 if mv[j] else 0)
            if any(x < 0 for x in ng) or sum(ng) > gmax: continue
            key = tuple(ng); r = sum(mv)
            if out.get(key, -1) < r: out[key] = r
    return out
def solve(n, gmax, K=300):
    start = tuple([0] * (n - 1)); adj = {start: None}; st = [start]
    while st:
        s = st.pop(); a = succ(s, gmax); adj[s] = a
        for t in a:
            if t not in adj: adj[t] = None; st.append(t)
    S = list(adj); V = dict.fromkeys(S, 0.0)
    for k in range(K):
        W = {s: 0.5 * V[s] + 0.5 * max(r + V[t] for t, r in adj[s].items()) for s in S}
        diff = [W[s] - V[s] for s in S]; V = W
    return len(S), round(2 * max(diff) / (3 * n), 5), round(2 * min(diff) / (3 * n), 5)
if __name__ == "__main__":
    gmax = int(sys.argv[1])
    for n in map(int, sys.argv[2:]): print("n", n, "gmax", gmax, solve(n, gmax), flush=True)
