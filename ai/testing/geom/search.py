"""Search layer: declarative queries over configurations in a bounded box.

Building blocks (all exact unless stated):
  box(lo, hi), free cells                       -- bounded region
  candidates(world, region, blocks, valid)      -- every single placement (pos, block) passing a STATIC filter
  piston_candidates(...)                        -- (pos, facing) dominoes {base, head}
  max_domino_packing(cands)                     -- exact maximum set of pairwise-disjoint dominoes (bipartite matching)
  max_packing(cands, foot)                      -- exact branch-and-bound for arbitrary footprints
  update_closure(cands, init, spread)           -- fixpoint of "who can be woken": cheap sound upper-bound filter
  dedupe(worlds, group)                         -- symmetry reduction (canonical form under `group`)
  enumerate_worlds(...)                         -- bounded enumeration of block placements with symmetry dedupe
  Query                                         -- bundles candidates + objective + static bound + engine verification
  engine_search(query, ...)                     -- randomised matching + hill climbing, every score from the REAL engine
Symmetry: STATIC predicates (signals, pushability, resolver sets) are invariant under model.D4 (horizontal dihedral);
DYNAMIC behaviour is not (update orders W,E,D,U,N,S, hash order): use group=IDENTITY for anything run on the engine.
"""
import itertools, random
from model import *
import oracle

IDENTITY = [(False, 1, 1)]
D4G = D4


# ---- regions --------------------------------------------------------------------------------------------
def box(lo, hi):
    """All cells with lo <= p <= hi (inclusive)."""
    return [(x, y, z) for x in range(lo[0], hi[0] + 1) for y in range(lo[1], hi[1] + 1) for z in range(lo[2], hi[2] + 1)]


def cube(r): return box((-r, -r, -r), (r, r, r))


# ---- candidates -----------------------------------------------------------------------------------------
def piston_foot(c):
    """Footprint of a piston candidate ((pos, facing)): base + head cell."""
    p, f = c
    return frozenset((p, rel(p, f)))


def candidates(world, region, blocks, valid=lambda w, p, b: True, foot=lambda p, b: (p,)):
    """All placements (p, b) with p in region, b in blocks(p) (iterable of blocks), footprint free in `world`,
    and valid(world, p, b) (a static predicate evaluated on the unmodified world)."""
    out = []
    for p in region:
        for b in blocks(p):
            if any(q in world for q in foot(p, b)): continue
            if valid(world, p, b): out.append((p, b))
    return out


def piston_candidates(world, region, facings, extra=lambda w, p, f: True, sticky=False):
    """Pistons (pos, facing) whose base and head cell are free and that are powered (static piston_signal)."""
    out = []
    for p in region:
        if p in world: continue
        for f in facings:
            if rel(p, f) in world: continue
            if piston_signal(world, p, f) and extra(world, p, f): out.append((p, f))
    return out


# ---- exact packings ---------------------------------------------------------------------------------------
def _pairs(cands):
    """bipartite adjacency of dominoes by cell parity"""
    adj = {}
    for c in cands:
        p, f = c; q = rel(p, f)
        a, b = (p, q) if sum(p) % 2 == 0 else (q, p)
        adj.setdefault(a, {})[b] = c
    return adj


def max_domino_packing(cands, rng=None):
    """Maximum set of pairwise disjoint dominoes (pos, facing) = maximum matching on the (bipartite) cell grid.
    EXACT.  With rng: a uniformly-shuffled maximum matching (used by engine_search)."""
    adj = _pairs(cands)
    keys = list(adj)
    if rng: rng.shuffle(keys)
    match = {}

    def aug(u, seen):
        vs = list(adj[u])
        if rng: rng.shuffle(vs)
        for v in vs:
            if v in seen: continue
            seen.add(v)
            if v not in match or aug(match[v], seen):
                match[v] = u; return True
        return False
    for u in keys: aug(u, set())
    return [adj[u][v] for v, u in match.items()]


def max_packing(cands, foot, weight=lambda c: 1, forced=()):
    """EXACT maximum-weight set of candidates with pairwise disjoint footprints (branch and bound; small inputs).
    Bound = cheap: weight of remaining candidates that are still compatible, one per free cell sharing."""
    cands = sorted(cands, key=lambda c: -weight(c))
    feet = [frozenset(foot(c)) for c in cands]
    best = [0, []]
    used0 = set()
    for c in forced: used0 |= set(foot(c))

    def rec(i, used, cur, w):
        if w > best[0]: best[0], best[1] = w, cur[:]
        if i == len(cands): return
        # bound: remaining compatible candidates, each counted at most once per distinct cell budget
        rest = [(weight(cands[j]), feet[j]) for j in range(i, len(cands)) if not (feet[j] & used)]
        if w + sum(x for x, _ in rest) <= best[0]: return
        if rest:
            cells = set().union(*(f for _, f in rest))
            minf = min(len(f) for _, f in rest)
            if w + (len(cells) // minf) * max(x for x, _ in rest) <= best[0]: return
        if not (feet[i] & used):
            cur.append(cands[i]); rec(i + 1, used | feet[i], cur, w + weight(cands[i])); cur.pop()
        rec(i + 1, used, cur, w)
    rec(0, used0, list(forced), sum(weight(c) for c in forced))
    return best[0], best[1]


def update_closure(cands, init, spread):
    """Sound reachability filter for dynamic questions: a candidate (pos, ...) can only react if a block update
    reaches its cell; if it reacts, `spread(c)` (set of cells it updates) joins.  Returns the reachable subset."""
    U = set(init); got = []; left = list(cands); ch = True
    while ch:
        ch = False
        for c in left[:]:
            if c[0] in U:
                got.append(c); left.remove(c); U |= set(spread(c)); ch = True
    return got


def piston_spread(c):
    """cells updated when a piston candidate fires (its neighbours and its head's neighbours; Engine.lean)"""
    p, f = c
    return set(neighbors_updated(p)) | set(neighbors_updated(rel(p, f)))


# ---- symmetry-reduced enumeration -------------------------------------------------------------------------------
def dedupe(worlds, group=D4G):
    """Keep one world per orbit (translation + `group`).  Use IDENTITY for engine-run questions."""
    seen, out = set(), []
    for w in worlds:
        k = canonical(w, group)
        if k not in seen: seen.add(k); out.append(w)
    return out


def enumerate_worlds(region, palette, max_blocks, base=None, group=D4G, accept=lambda w: True, limit=200000):
    """All worlds = base + <= max_blocks placements chosen from region x palette (palette: list of blocks),
    deduplicated up to `group`.  `limit` guards the combinatorial explosion (raises)."""
    base = dict(base or {})
    slots = [p for p in region if p not in base]
    seen, out, n = set(), [], 0
    for k in range(max_blocks + 1):
        for cells in itertools.combinations(slots, k):
            for bl in itertools.product(palette, repeat=k):
                n += 1
                if n > limit: raise RuntimeError('enumerate_worlds: limit exceeded')
                w = dict(base); w.update(zip(cells, bl))
                key = canonical(w, group)
                if key in seen: continue
                seen.add(key)
                if accept(w): out.append(w)
    return out


def single_changes(world, region, palette):
    """All worlds obtained from `world` by replacing ONE cell of the region by a block of the palette
    (AIR allowed in the palette = removal); yields (pos, block, new_world)."""
    for p in region:
        for b in palette:
            if get(world, p) == b: continue
            w = dict(world)
            if is_air(b): w.pop(p, None)
            else: w[p] = b
            yield p, b, w


# ---- queries ---------------------------------------------------------------------------------------------------
class Query:
    """A packing-style query: choose a set S of placements (disjoint footprints) among `cands` (static candidates)
    maximising len(S), then check it on the engine.
      static_optimum()  -> (bound, witness)   exact for dominoes (matching); a sound upper bound if `reach` filters
      to_world(S)       -> (world, triggers)  how to build the engine configuration from a set
      score(trace)      -> int                what the engine measures (default max extended pistons)"""

    def __init__(self, name, cands, to_world, score=lambda tr: tr.max_extended(), ticks=6, reach=None):
        self.name, self.cands, self.to_world, self.score, self.ticks = name, cands, to_world, score, ticks
        self.reach = reach  # optional (cands -> reachable cands)

    def pool(self): return self.reach(self.cands) if self.reach else self.cands

    def static_optimum(self):
        w = max_domino_packing(self.pool())
        return len(w), w

    def verify(self, S):
        """engine score of one set"""
        return self.verify_many([S])[0]

    def verify_many(self, sets, workers=8):
        jobs = [(*self.to_world(S), self.ticks) for S in sets]
        return [self.score(t) for t in oracle.run_many(jobs, workers)]


def engine_search(q, rounds=3, batch=40, seed=1, log=print):
    """Randomised matching + hill climbing.  Every evaluation is the real engine.  Stops when the static bound
    is met (then the value is PROVEN optimal: bound <= found <= bound) or after `rounds`.
    Returns (best, set, bound)."""
    rng = random.Random(seed)
    pool = q.pool(); bound, _ = q.static_optimum()
    cells_of = lambda c: set(piston_foot(c))
    best = (0, [])
    for r in range(rounds):
        sets, seen = [], set()
        for _ in range(batch):
            S = max_domino_packing(pool, rng); k = tuple(sorted(S))
            if k not in seen: seen.add(k); sets.append(S)
        res = q.verify_many(sets); i = max(range(len(sets)), key=lambda i: res[i])
        if res[i] > best[0]: best = (res[i], sets[i])
        log(f'  round {r}: best {best[0]} (bound {bound})')
        if best[0] >= bound: break
        S, cur, improved = best[1], best[0], True
        while improved and cur < bound:
            improved = False
            moves = []
            for c in pool:
                if c not in S:
                    used = cells_of(c)
                    moves.append([s for s in S if not (cells_of(s) & used)] + [c])
            moves += [[s for s in S if s != x] for x in S]
            res = q.verify_many(moves); m = max(res)
            if m > cur: cur = m; S = moves[res.index(m)]; improved = True
        if cur > best[0]: best = (cur, S)
        if best[0] >= bound: break
    return best[0], best[1], bound


def all_packings(cands, foot, minsize):
    """Every set of pairwise-disjoint candidates with >= minsize members (exhaustive backtracking, pruned by size)."""
    out = []; feet = [frozenset(foot(c)) for c in cands]

    def rec(i, S, used):
        if len(S) + len(cands) - i < minsize: return
        if i == len(cands):
            out.append(S[:]); return
        if not (feet[i] & used):
            S.append(cands[i]); rec(i + 1, S, used | feet[i]); S.pop()
        rec(i + 1, S, used)
    rec(0, [], frozenset())
    return out


def exhaustive_optimum(q, minsize):
    """Engine value of EVERY disjoint set with >= minsize members: (max, set, n_sets).  If max is None no such set exists.
    Combined with a smaller found value this PROVES optimality when no set reaches more than the found value."""
    sets = all_packings(q.pool(), piston_foot, minsize)
    if not sets: return None, None, 0
    res = q.verify_many(sets)
    i = max(range(len(sets)), key=lambda i: res[i])
    return res[i], sets[i], len(sets)
