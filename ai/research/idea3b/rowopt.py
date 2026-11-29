# Exact optimum (window-synchronous) of ONE finite row of n +x pistons, with <=H help moves per window
# allowed only for the REARMOST block (models a slime/sticky helper). State = gap list between consecutive blocks.
# Each window: in each run (maximal contiguous segment) at most one pusher; pusher at run index i pushes i+1..end (<=12, >=1).
# Max mean reward (blocks moved per window) by value iteration; speed = mean/(3n).
import sys, itertools
def runs_of(g):  # g: tuple of gaps (0 = contiguous) between blocks 0..n-1
    runs = []; st = 0
    for i, x in enumerate(g):
        if x > 0: runs.append((st, i)); st = i + 1
    runs.append((st, len(g))); return runs
def succ(g, gmax, H):
    n = len(g) + 1; rs = runs_of(g); out = {}
    choices = []
    for (a, b) in rs:
        m = b - a + 1; opts = [None]
        for i in range(a, b):  # pusher index i, pushed i+1..b
            if b - i <= 12: opts.append(i)
        choices.append(opts)
    for ch in itertools.product(*choices):
        moved = [False] * n
        for (a, b), i in zip(rs, ch):
            if i is not None:
                for j in range(i + 1, b + 1): moved[j] = True
        helps = [0]
        if H and not moved[0] and g and g[0] > 0 and all(i != 0 for i in ch if i is not None): helps.append(1)
        for h in helps:
            mv = moved[:]
            if h: mv[0] = True
            ng = list(g)
            for j in range(n - 1):  # gap between j and j+1 changes by mv[j+1]-mv[j]
                ng[j] += (1 if mv[j + 1] else 0) - (1 if mv[j] else 0)
            if any(x < 0 for x in ng) or sum(ng) > gmax: continue
            r = sum(mv); key = tuple(ng)
            if out.get(key, -1) < r: out[key] = r
    return out
def solve(n, gmax, H, K=400):
    start = tuple([0] * (n - 1)); adj = {}; st = [start]; adj[start] = None
    while st:
        s = st.pop(); a = succ(s, gmax, H); adj[s] = a
        for t in a:
            if t not in adj: adj[t] = None; st.append(t)
    S = list(adj); V = dict.fromkeys(S, 0.0)
    for k in range(K):
        W = {s: 0.5 * V[s] + 0.5 * max(r + V[t] for t, r in adj[s].items()) for s in S}
        diff = [W[s] - V[s] for s in S]; V = W
    return len(S), 2 * max(diff) / (3 * n), 2 * min(diff) / (3 * n)
if __name__ == "__main__":
    H = int(sys.argv[1]); gmax = int(sys.argv[2])
    for n in map(int, sys.argv[3:]):
        print("n", n, "H", H, "gmax", gmax, "states, speed ub, lb:", solve(n, gmax, H), flush=True)
