"""(2026-12-08: the start is centred by the placement's BOUNDING BOX, not the cube; drv_cube.c only simulates placements touching the x/y/z = 0 faces.)
Geometry kind `cube` (problem/cubic_force): N blocks in the cells of a size^3 cube (any cells, not nec. connected), each one of the
run's K non-air codes, + the cell t that receives ONE block update (must be a piston, else the state is pruned).
Same interface as shapes.Table (total, decode, tokens, from_tokens, state, spec) so problems.py / bfdriver.py treat both as encoding "shapes".
The native driver is ai/flat/c/drv_cube.c: both decode an index the same way (check: `umcube ... S idx` vs state()).
  idx = ((placement * K^N) + labelling) * N + t
  placement = rank of the ascending cell numbers c_0 < .. < c_{N-1} (c = x + size*y + size^2*z): sum comb(c_i, i+1)
  labelling = sum code_i * K^i (code_i = digit of the i-th cell);  t = index (0..N-1) of the updated cell."""
import hashlib, math, os, tempfile

DIRS = {"down": 0, "up": 1, "north": 2, "south": 3, "west": 4, "east": 5}   # umengine.h D_*
T = {"sandstone": 1, "glass": 2, "cyan_glazed_terracotta": 3, "redstone_block": 4, "slime_block": 5, "honey_block": 6, "observer": 7,
     "redstone_lamp": 9, "piston": 10, "sticky_piston": 10, "iron_trapdoor": 13}   # umengine.h T_* (note_block / honey are not in this problem)


def parse(st):
    n, _, r = st.partition("[")
    return n, dict(kv.split("=") for kv in r.rstrip("]").split(",")) if r else {}


def pack(st):
    """block state string -> packed BS of umengine.h (`mk(t, f, b1, b2, b3)`: t | f<<4 | b1<<7 | b2<<8 | b3<<9)."""
    n, p = parse(st); t = T[n]; f = DIRS[p.get("facing", "north")]; b = lambda k: int(p.get(k, "false") == "true")
    if n == "piston" or n == "sticky_piston": return t | f << 4 | b("extended") << 7 | (n == "sticky_piston") << 8
    if n == "observer": return t | f << 4 | b("powered") << 7
    if n == "redstone_lamp": return t | b("lit") << 7
    if n == "cyan_glazed_terracotta": return t | f << 4
    if n == "iron_trapdoor": return t | f << 4 | b("powered") << 7 | (p.get("half", "bottom") == "top") << 8 | b("open") << 9
    return t


class Table:
    def __init__(s, c):
        g = c["geometry"]; w = c.get("world") or {}
        s.size = int(g.get("size", 4)); s.n = int(g.get("count", 0)); s.wsize = list(w.get("size", [16, 16, 16]))
        s.codes = list(c["alphabet"]); s.blocks = {a: c["blocks"][a] for a in s.codes}; s.k = len(s.codes)
        s.pist = {a for a in s.codes if parse(s.blocks[a])[0] in ("piston", "sticky_piston")}
        s.fire = (c.get("trigger") or {}).get("kind") == "fire"   # run 'fire': the updated cell t is an observer that FIRES (umtest `fire`), not a piston that gets a block update
        s.trig = {a for a in s.codes if parse(s.blocks[a])[0] == "observer"} if s.fire else s.pist
        s.ncell = s.size ** 3; s.npl = math.comb(s.ncell, s.n); s.pb = s.k ** s.n * s.n; s.total = s.npl * s.pb
        s.prunes = list(c.get("prune", []))
        key = repr([s.size, s.n, s.wsize, [pack(s.blocks[a]) for a in s.codes]])
        s.path = os.path.join(tempfile.gettempdir(), "umcube_spec_" + hashlib.sha256(key.encode()).hexdigest()[:16] + ".txt")

    def spec(s):
        """writes the SPEC file of drv_cube.c (K, then the packed BS of each code); returns its path."""
        txt = f"{s.k}\n" + "".join(f"{pack(s.blocks[a])}\n" for a in s.codes)
        try:
            if open(s.path).read() == txt: return s.path   # shared by all workers (and runs): never truncate a file another process is reading
        except OSError: pass
        tmp = f"{s.path}.{os.getpid()}"
        with open(tmp, "w") as f: f.write(txt)
        os.replace(tmp, s.path)   # atomic: readers see the old or the new complete file
        return s.path

    def decode(s, idx):
        """-> (cells [(x,y,z)] ascending cell number, code per cell, t)"""
        t = idx % s.n; idx //= s.n; lab = idx % s.k ** s.n; r = idx // s.k ** s.n
        cs, n = [], s.ncell
        for i in range(s.n, 0, -1):
            x = n - 1
            while math.comb(x, i) > r: x -= 1
            r -= math.comb(x, i); cs.append(x); n = x
        cs.reverse(); labs = []
        for _ in range(s.n): labs.append(s.codes[lab % s.k]); lab //= s.k
        return [(c % s.size, c // s.size % s.size, c // s.size ** 2) for c in cs], labs, t

    def encode(s, cells, labs, t):
        order = sorted(range(s.n), key=lambda i: cells[i][0] + s.size * cells[i][1] + s.size ** 2 * cells[i][2])
        cn = [cells[i][0] + s.size * cells[i][1] + s.size ** 2 * cells[i][2] for i in order]
        pl = sum(math.comb(c, i + 1) for i, c in enumerate(cn)); lab = sum(s.codes.index(labs[i]) * s.k ** j for j, i in enumerate(order))
        return ((pl * s.k ** s.n + lab) * s.n) + order.index(t)

    def state(s, idx, origin=(0, 0, 0)):
        """[(x, y, z, block state)] (origin + world-relative coords) + trigger position (None if the updated cell is no piston)."""
        cells, labs, t = s.decode(idx)
        mn = [min(c[i] for c in cells) for i in range(3)]; ext = [max(c[i] for c in cells) - mn[i] + 1 for i in range(3)]   # bounding box centred (drv_cube.c worldP)
        off = [origin[i] + (s.wsize[i] - ext[i]) // 2 - mn[i] for i in range(3)]
        out = [(c[0] + off[0], c[1] + off[1], c[2] + off[2], s.blocks[a]) for c, a in zip(cells, labs)]
        return out, (tuple(cells[t][i] + off[i] for i in range(3)) if labs[t] in s.trig else None)

    def tokens(s, idx):
        """one token per cell 'xyz' (single digits) + code; last 'T<k>' = the k-th cell (ascending) is updated."""
        cells, labs, t = s.decode(idx)
        return [f"{x}{y}{z}{a}" for (x, y, z), a in zip(cells, labs)] + [f"T{t}"]

    def from_tokens(s, tk):
        cells = [(int(x[0]), int(x[1]), int(x[2])) for x in tk[:-1]]; labs = [x[3:] for x in tk[:-1]]
        return s.encode(cells, labs, sorted(range(s.n), key=lambda i: cells[i][0] + s.size * cells[i][1] + s.size ** 2 * cells[i][2])[int(tk[-1][1:])])


def table_of(c): return Table(c)
