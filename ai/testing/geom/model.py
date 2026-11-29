"""Exact Python mirror of the STATIC rules of the Lean model (lean/UM/Basic, Block, State, Resolver, Engine).
Cross-checked against Lean by xcheck.py (random worlds).  No dynamics here (see oracle.py).

Positions: (x,y,z) int tuples.  Directions: strings in VALUES order (Direction.values: D,U,N,S,W,E).
Blocks: tuples whose first item is the kind:
  ('air',) ('sandstone',) ('glass',) ('terracotta',f) ('redstone',) ('slime',) ('honey',)
  ('observer',f,powered) ('note',instrument,note,powered) ('lamp',lit)
  ('piston',sticky,f,extended) ('head',sticky,f,short) ('moving',sticky,f)
A world is a dict pos->block; missing = air (use W.get / `get(world,p)`).
"""
VALUES = ['down', 'up', 'north', 'south', 'west', 'east']          # Dir.values
STEP = {'down': (0, -1, 0), 'up': (0, 1, 0), 'north': (0, 0, -1),
        'south': (0, 0, 1), 'west': (-1, 0, 0), 'east': (1, 0, 0)}
OPP = {'down': 'up', 'up': 'down', 'north': 'south', 'south': 'north', 'west': 'east', 'east': 'west'}
AXIS = {'down': 'y', 'up': 'y', 'north': 'z', 'south': 'z', 'west': 'x', 'east': 'x'}
DATA3D = {d: i for i, d in enumerate(VALUES)}
UPDATE_ORDER = ['west', 'east', 'down', 'up', 'north', 'south']    # NeighborUpdater.UPDATE_ORDER
SHAPE_ORDER = ['west', 'east', 'north', 'south', 'down', 'up']     # BlockBehaviour.UPDATE_SHAPE_ORDER
HORIZ = ['north', 'south', 'west', 'east']

AIR = ('air',)


def rel(p, d, k=1):
    s = STEP[d]
    return (p[0] + k * s[0], p[1] + k * s[1], p[2] + k * s[2])


def get(w, p):
    return w.get(p, AIR)


# ---- block constructors -------------------------------------------------------------------------
def Obs(f, powered=True): return ('observer', f, powered)
def Piston(f, sticky=False, ext=False): return ('piston', sticky, f, ext)
def Head(f, sticky=False, short=False): return ('head', sticky, f, short)
def Terracotta(f): return ('terracotta', f)
def Note(instr='harp', note=0, powered=False): return ('note', instr, note, powered)
def Lamp(lit=False): return ('lamp', lit)
RS = ('redstone',); SAND = ('sandstone',); GLASS = ('glass',); SLIME = ('slime',); HONEY = ('honey',)


# ---- static block properties (Block.lean) ----------------------------------------------------------
def is_air(b): return b[0] == 'air'


def push_reaction(b):
    k = b[0]
    if k in ('piston', 'head'): return 'immoveable'
    if k == 'terracotta': return 'push'
    return 'pushPull'


def unbreakable(b): return b[0] == 'moving'
def has_be(b): return b[0] == 'moving'
def conductor(b): return b[0] in ('sandstone', 'terracotta', 'slime', 'note', 'lamp')


def signal(b, d):
    if b[0] == 'observer' and b[2]: return 15 if b[1] == d else 0
    if b[0] == 'redstone': return 15
    return 0


def direct_signal(b, d):
    if b[0] == 'observer' and b[2]: return 15 if b[1] == d else 0
    return 0


def facing(b):
    k = b[0]
    if k in ('piston', 'head', 'moving'): return b[2]
    if k in ('observer', 'terracotta'): return b[1]
    return 'north'


def btype(b):
    """BType name (piston/sticky distinct)."""
    if b[0] == 'piston': return 'stickyPiston' if b[1] else 'piston'
    return {'redstone': 'redstoneBlock', 'note': 'noteBlock'}.get(b[0], b[0])


# ---- signals (State.lean) -----------------------------------------------------------------------------
def direct_signal_to(w, p):
    return max([direct_signal(get(w, rel(p, d)), d) for d in VALUES])


def signal_at(w, p, d):
    b = get(w, p)
    if conductor(b): return max(signal(b, d), direct_signal_to(w, p))
    return signal(b, d)


def has_signal(w, p, d): return signal_at(w, p, d) > 0


def has_neighbor_signal(w, p): return any(has_signal(w, rel(p, d), d) for d in VALUES)


def piston_signal(w, p, f):
    """PistonBaseBlock.getNeighborSignal (quasi-connectivity)."""
    return (any(d != f and has_signal(w, rel(p, d), d) for d in VALUES)
            or has_signal(w, p, 'down')
            or any(d != 'down' and has_signal(w, rel(rel(p, 'up'), d), d) for d in VALUES))


def is_pushable(b, direction, allow_destroy, conn):
    """PistonBaseBlock.isPushable (world = Z^3, no height checks)."""
    if is_air(b): return True
    if b[0] == 'piston': return False if b[3] else not has_be(b)
    if unbreakable(b): return False
    pr = push_reaction(b)
    if pr == 'immoveable': return False
    if pr == 'popped': return allow_destroy
    if pr == 'push': return direction == conn
    return not has_be(b)


# ---- resolver (Resolver.lean) -----------------------------------------------------------------------
def is_sticky(b): return b[0] in ('slime', 'honey')


def can_stick(a, b):
    if a[0] == 'honey' and b[0] == 'slime': return False
    if a[0] == 'slime' and b[0] == 'honey': return False
    return is_sticky(a) or is_sticky(b)


def reorder(l, blocks_added, collision):
    n = len(l)
    return l[:collision] + l[n - blocks_added:] + l[collision:][:n - blocks_added - collision]


class _Res:
    def __init__(self, w, piston_pos, d, extending):
        self.w, self.pp, self.pd, self.ext = w, piston_pos, d, extending
        self.push_dir = d if extending else OPP[d]
        self.to_push, self.to_destroy = [], []

    def pushable(self, b, direction, allow, conn): return is_pushable(b, direction, allow, conn)

    def add_block_line(self, start, d):
        w = self.w
        ns = get(w, start)
        if is_air(ns): return True
        if not self.pushable(ns, self.push_dir, False, d): return True
        if start == self.pp: return True
        if start in self.to_push: return True
        if 1 + len(self.to_push) > 12: return False
        size, bc = len(self.to_push), 1
        while is_sticky(ns):                                   # backward sticky chain
            pos = rel(start, OPP[self.push_dir], bc)
            nn = get(w, pos)
            if (is_air(nn) or not can_stick(ns, nn) or not self.pushable(nn, self.push_dir, False, OPP[self.push_dir])
                    or pos == self.pp):
                break
            if bc + 1 + size > 12: return False
            ns, bc = nn, bc + 1
        self.to_push += [rel(start, OPP[self.push_dir], i) for i in range(bc - 1, -1, -1)]
        i = 1
        blocks_added = bc
        while True:                                            # forward loop
            pos = rel(start, self.push_dir, i)
            if pos in self.to_push:
                cp = self.to_push.index(pos)
                self.to_push = reorder(self.to_push, blocks_added, cp)
                last = cp + blocks_added
                for j in range(last + 1):
                    bp = self.to_push[j]
                    if is_sticky(get(w, bp)) and not self.add_branching(bp): return False
                return True
            ns2 = get(w, pos)
            if is_air(ns2): return True
            if not self.pushable(ns2, self.push_dir, True, self.push_dir) or pos == self.pp: return False
            if push_reaction(ns2) == 'popped':
                self.to_destroy.append(pos); return True
            if len(self.to_push) >= 12: return False
            self.to_push.append(pos); blocks_added += 1; i += 1

    def add_branching(self, from_pos):
        fs = get(self.w, from_pos)
        for d in VALUES:
            if AXIS[d] != AXIS[self.push_dir]:
                np = rel(from_pos, d)
                if can_stick(get(self.w, np), fs) and not self.add_block_line(np, d): return False
        return True


def resolve(w, piston_pos, d, extending):
    """PistonStructureResolver.resolve -> (ok, to_push, to_destroy) (lists as left at return, like Lean)."""
    r = _Res(w, piston_pos, d, extending)
    start = rel(piston_pos, d) if extending else rel(piston_pos, d, 2)
    ns = get(w, start)
    if not r.pushable(ns, r.push_dir, False, d):
        if extending and push_reaction(ns) == 'popped': return True, [], [start]
        return False, [], []
    if not r.add_block_line(start, r.push_dir): return False, r.to_push, r.to_destroy
    i = 0
    while i < len(r.to_push):
        if is_sticky(get(w, r.to_push[i])) and not r.add_branching(r.to_push[i]):
            return False, r.to_push, r.to_destroy
        i += 1
    return True, r.to_push, r.to_destroy


# ---- Engine.lean: neighbourhoods and the piston recheck decision --------------------------------------
def neighbors_updated(p, skip=None):
    """updateNeighborsAt: cells receiving neighborChanged, in order (MultiNeighborUpdate)."""
    return [rel(p, d) for d in UPDATE_ORDER if d != skip]


def shape_updated(p):
    """updateNeighbourShapes: cells whose updateShape runs (SHAPE_ORDER), with the direction seen from them."""
    return [(rel(p, d), OPP[d]) for d in SHAPE_ORDER]


def observer_front_updates(p, f):
    """ObserverBlock.updateNeighborsInFront: simple update of the cell behind, then multi (skipping f)."""
    op = rel(p, OPP[f])
    return [op] + [rel(op, d) for d in UPDATE_ORDER if d != f]


def check_if_extend(w, p):
    """Block events queued by checkIfExtend at piston cell p (no moving-block entity in the world):
    list of (pos, type, b0, b1)."""
    b = get(w, p)
    assert b[0] == 'piston'
    _, sticky, f, extended = b
    ext = piston_signal(w, p, f)
    t = btype(b)
    if ext and not extended:
        ok, _, _ = resolve(w, p, f, True)
        return [(p, t, 0, DATA3D[f])] if ok else []
    if not ext and extended:
        assert get(w, rel(p, f, 2))[0] != 'moving'
        return [(p, t, 1, DATA3D[f])]
    return []


# ---- symmetry (static rules only) -----------------------------------------------------------------------
def _dihedral():
    """The 8 symmetries of the square acting on horizontal directions (y fixed): static rules are invariant
    (up/down are special through quasi-connectivity, so y is never mixed with x/z)."""
    out = []
    for swap in (False, True):
        for sx in (1, -1):
            for sz in (1, -1):
                out.append((swap, sx, sz))
    return out


D4 = _dihedral()


def sym_pos(g, p):
    swap, sx, sz = g
    x, y, z = p
    if swap: x, z = z, x
    return (sx * x, y, sz * z)


def sym_dir(g, d):
    if d in ('up', 'down'): return d
    swap, sx, sz = g
    v = STEP[d]
    x, z = v[0], v[2]
    if swap: x, z = z, x
    x, z = sx * x, sz * z
    for k, s in STEP.items():
        if s == (x, 0, z): return k


def sym_block(g, b):
    k = b[0]
    if k in ('terracotta',): return (k, sym_dir(g, b[1])) + b[2:]
    if k == 'observer': return (k, sym_dir(g, b[1]), b[2])
    if k == 'piston': return (k, b[1], sym_dir(g, b[2]), b[3])
    if k == 'head': return (k, b[1], sym_dir(g, b[2]), b[3])
    if k == 'moving': return (k, b[1], sym_dir(g, b[2]))
    return b


def sym_world(g, w): return {sym_pos(g, p): sym_block(g, b) for p, b in w.items()}


def canonical(w, group=D4):
    """Canonical representative of a world under `group` (translation-normalised, hashable)."""
    best = None
    for g in group:
        ww = sym_world(g, w)
        if not ww: return ()
        m = tuple(min(p[i] for p in ww) for i in range(3))
        key = tuple(sorted(((p[0] - m[0], p[1] - m[1], p[2] - m[2]), b) for p, b in ww.items()))
        if best is None or key < best: best = key
    return best
