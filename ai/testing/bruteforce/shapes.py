"""Geometry `shapes`: free 3D placements of a finite block budget (problem.toml: [budget] + geometry.kind = "shapes").

A state of a run = (section, placement, labelling, piston facings, trigger):
  section    : a sub-multiset of the budget (sizes = "up_to", default: every count <= budget, total >= components) or the budget
               itself (sizes = "exact"); sections in order of total n, then counts (little endian over the budget codes).
  placement  : n cells (n = total of the section) forming exactly `components` face-connected components (polycubes), translated so
               the min corner is (0,0,0), and placed at the centre of the world box ([world] size). For components >= 2 every
               component must be LINKED to the others (the link graph is connected):
                 P, Q linked  <=>  some p in P, q in Q with |dy| <= 1 and ( |dz| <= 1 and 2 <= |dx| <= 1 + gap
                                                                        or |dx| <= 1 and 2 <= |dz| <= 1 + gap
                                                                        or |dx| <= 1 and |dz| <= 1 )
               i.e. seen along x (or z) the two shadows overlap or touch, edges included (slime can stick), y is never skipped,
               and at most `gap` air cells separate them along the viewing axis. Components never touch by a face (else they
               would be one component).
  labelling  : which block of the budget goes in which cell (multiset permutations, cells in placement order).
  facings    : every piston / sticky piston: one of the run's `facings` (geometry.facings, default all 6: down, up, north, south, west,
               east, in that order), retracted. Others have no facing.
  prune mixed_facing [H] (native, drv_shapes.c): states whose pistons all face the same way (0 or 1 piston included) get byte 255.
  trigger    : one block update delivered to the k-th piston (cells in placement order), before tick 1. Placement is silent.
raw index = section offset + ((placement * NL + labelling) * F^np + facings) * max(1, np) + trigger
             (F = number of allowed facings; facing digits little endian in piston order, digit d = facings[d];
              np = pistons of the section; no piston: trigger = none).
ASSUMPTIONS (flagged, important): pistons start RETRACTED (no extended pistons / heads in a start state); the start state is static,
placed silently, and the only action is one update to one piston. components >= 2 is implemented but HALTED (state counts explode:
type B ~2.4e12 per 7-block run; needs pruning, not designed yet).
The placement and labelling tables are generated here and written to a table file that the C driver (ai/flat/c/drv_shapes.c)
reads, so Python (decode for the GUI, re-checks) and C (search) decode the same way by construction."""
import functools, hashlib, itertools, json, os, struct

DIRS6 = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]
FACINGS = ["down", "up", "north", "south", "west", "east"]   # engine order (umengine.h D_*)
PISTONS = {"piston", "sticky_piston"}
CACHE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "shape_tables")


def norm(cells):
    mx, my, mz = (min(c[i] for c in cells) for i in range(3))
    return tuple(sorted((x - mx, y - my, z - mz) for x, y, z in cells))




@functools.lru_cache(None)
def polycubes(n):
    """fixed polycubes (translation classes) of size n, each a sorted tuple of cells with min corner (0,0,0). Sorted list."""
    cur = {((0, 0, 0),)}
    for _ in range(n - 1):
        nxt = set()
        for s in cur:
            ss = set(s)
            for x, y, z in s:
                for dx, dy, dz in DIRS6:
                    c = (x + dx, y + dy, z + dz)
                    if c not in ss: nxt.add(norm(s + (c,)))
        cur = nxt
    return sorted(cur)


def components(cells):
    ss, out, seen = set(cells), [], set()
    for c in cells:
        if c in seen: continue
        st, k = [c], []; seen.add(c)
        while st:
            q = st.pop(); k.append(q)
            for d in DIRS6:
                r = (q[0] + d[0], q[1] + d[1], q[2] + d[2])
                if r in ss and r not in seen: seen.add(r); st.append(r)
        out.append(k)
    return out


def close(p, q, gap):
    dx, dy, dz = abs(p[0] - q[0]), abs(p[1] - q[1]), abs(p[2] - q[2])
    return dy <= 1 and ((dz <= 1 and dx <= 1 + gap) or (dx <= 1 and dz <= 1 + gap))


def linked(P, Q, gap):
    return any(close(p, q, gap) for p in P for q in Q)


def placements(n, m, gap, size):
    return _placements(n, m, gap, tuple(size))


@functools.lru_cache(None)
def _placements(n, m, gap, size):
    """sorted list of placements: n cells, exactly m face-components, link graph connected, bounding box within `size`."""
    if m == 1: return [s for s in polycubes(n) if all(max(c[i] for c in s) < size[i] for i in range(3))]
    out = set()
    # grow: a placement with m components = a placement with m-1 components (n-k cells) + one more polycube of k cells linked to it
    for k in range(1, n - (m - 1) + 1):
        for base in placements(n - k, m - 1, gap, size):
            bset = set(base); comps = components(base)
            for P in polycubes(k):
                ext = [max(c[i] for c in P) for i in range(3)]
                bb = [max(c[i] for c in base) for i in range(3)]
                rng = [range(-ext[i] - 2 - gap, bb[i] + 3 + gap) for i in range(3)]
                for ox in rng[0]:
                    for oy in range(-ext[1] - 1, bb[1] + 2):
                        for oz in rng[2]:
                            Q = [(x + ox, y + oy, z + oz) for x, y, z in P]
                            if any(c in bset for c in Q): continue
                            if any((c[0] + d[0], c[1] + d[1], c[2] + d[2]) in bset for c in Q for d in DIRS6): continue
                            if not linked(base, Q, gap): continue
                            s = norm(list(base) + Q)
                            if all(max(c[i] for c in s) < size[i] for i in range(3)): out.add(s)
    # the growth may also produce a set whose newest component is linked but an older one only through it: fine (graph connected).
    return sorted(out)


def labellings(counts):
    """multiset permutations: counts = [(code, k), ...]; lexicographic in the order given."""
    names = [c for c, _ in counts]; items = []
    def rec(left, cur):
        if not any(left): items.append(tuple(cur)); return
        for i, nm in enumerate(names):
            if left[i]: left[i] -= 1; cur.append(nm); rec(left, cur); cur.pop(); left[i] += 1
    rec([k for _, k in counts], [])
    return items


def base_name(st): return st.split("[", 1)[0].strip()


def sections(budget, m, sizes):
    """sub-multisets (tuples of counts in budget order) of a section list."""
    codes = list(budget)
    if sizes == "exact": return [tuple(budget[c] for c in codes)]
    out = [t for t in itertools.product(*[range(budget[c] + 1) for c in codes]) if sum(t) >= max(1, m)]
    return sorted(out, key=lambda t: (sum(t), t[::-1]))


class Table:
    """sections + placements + labellings of one run, cached in shape_tables/<hash>.bin (read by the C driver too).
    File 'UMSH3': u32 ncodes, then per code: u8 len + block base name; u32 nfac, nfac u8 facing (engine order, FACINGS index); u32 flags
    (bit 0 = prune mixed_facing); u32 nsizes, per size: u32 n, u32 count, count*n*3 int8 cells;
    u32 nsec, per section: u32 n, u32 np, u32 nlab, nlab*n u8 code index (cells in placement order)."""
    def __init__(s, budget, blocks, m=1, gap=1, size=(16, 16, 16), sizes="up_to", facings=None, mixed=False):
        s.budget = dict(budget); s.blocks = {c: blocks[c] for c in budget}; s.m, s.gap, s.size, s.sizes = m, gap, list(size), sizes
        s.fac = list(facings or FACINGS); s.mixed = bool(mixed)
        if not s.fac or any(f not in FACINGS for f in s.fac) or len(set(s.fac)) != len(s.fac): raise ValueError(f"bad facings {s.fac}")
        s.codes = list(budget); s.pist = {c for c in s.codes if base_name(s.blocks[c]) in PISTONS}
        key = json.dumps([s.budget, s.blocks, m, gap, s.size, sizes, s.fac, s.mixed], sort_keys=True); s.hash = hashlib.sha256(key.encode()).hexdigest()[:16]
        s.path = os.path.join(CACHE, f"{s.hash}.bin")
        if os.path.exists(s.path): s._read()
        else: s._build(); s._write()
        s._index()

    def _build(s):
        s.secs = []; s.place = {}
        for t in sections(s.budget, s.m, s.sizes):
            n = sum(t)
            if n not in s.place: s.place[n] = placements(n, s.m, s.gap, s.size)
            if not s.place[n]: continue
            s.secs.append({"n": n, "labs": labellings([(c, k) for c, k in zip(s.codes, t) if k])})

    def _index(s):
        s.off = []; o = 0
        for sec in s.secs:
            sec["np"] = sum(1 for c in sec["labs"][0] if c in s.pist); sec["nl"] = len(sec["labs"]); sec["nf"] = len(s.fac) ** sec["np"]; sec["nt"] = max(1, sec["np"])
            sec["size"] = len(s.place[sec["n"]]) * sec["nl"] * sec["nf"] * sec["nt"]; s.off.append(o); o += sec["size"]
        s.total = o

    def _write(s):
        os.makedirs(CACHE, exist_ok=True); tmp = s.path + ".tmp"; ci = {c: i for i, c in enumerate(s.codes)}
        with open(tmp, "wb") as f:
            f.write(b"UMSH3" + struct.pack("<I", len(s.codes)))
            for c in s.codes: nm = base_name(s.blocks[c]).encode(); f.write(bytes([len(nm)]) + nm)
            f.write(struct.pack("<I", len(s.fac)) + bytes(FACINGS.index(x) for x in s.fac) + struct.pack("<I", int(s.mixed)))
            f.write(struct.pack("<I", len(s.place)))
            for n, pl in sorted(s.place.items()):
                f.write(struct.pack("<2I", n, len(pl))); f.write(bytes(v & 255 for p in pl for c in p for v in c))
            f.write(struct.pack("<I", len(s.secs)))
            for sec in s.secs:
                np_ = sum(1 for c in sec["labs"][0] if c in s.pist)
                f.write(struct.pack("<3I", sec["n"], np_, len(sec["labs"]))); f.write(bytes(ci[x] for l in sec["labs"] for x in l))
        os.replace(tmp, s.path)

    def _read(s):
        b = open(s.path, "rb").read(); assert b[:5] == b"UMSH3", s.path; o = 5
        (nc,) = struct.unpack_from("<I", b, o); o += 4
        for _ in range(nc): o += 1 + b[o]
        (nf,) = struct.unpack_from("<I", b, o); o += 4 + nf + 4
        (ns,) = struct.unpack_from("<I", b, o); o += 4; s.place = {}
        for _ in range(ns):
            n, cnt = struct.unpack_from("<2I", b, o); o += 8
            cs = [v - 256 if v > 127 else v for v in b[o:o + cnt * n * 3]]; o += cnt * n * 3
            s.place[n] = [tuple(tuple(cs[(i * n + j) * 3:(i * n + j) * 3 + 3]) for j in range(n)) for i in range(cnt)]
        (nsec,) = struct.unpack_from("<I", b, o); o += 4; s.secs = []
        for _ in range(nsec):
            n, np_, nl = struct.unpack_from("<3I", b, o); o += 12
            s.secs.append({"n": n, "labs": [tuple(s.codes[x] for x in b[o + i * n:o + (i + 1) * n]) for i in range(nl)]}); o += nl * n

    def decode(s, idx):
        """raw index -> (cells, codes, facings per cell or None, trigger cell index or None)"""
        if not 0 <= idx < s.total: raise ValueError(f"index {idx} outside 0..{s.total - 1}")
        k = max(i for i, o in enumerate(s.off) if o <= idx); sec = s.secs[k]; idx -= s.off[k]
        idx, t = divmod(idx, sec["nt"]); idx, f = divmod(idx, sec["nf"]); pl, lb = divmod(idx, sec["nl"])
        cells, labs = s.place[sec["n"]][pl], sec["labs"][lb]; fac = [None] * len(cells); j = 0; pist = []
        for i, c in enumerate(labs):
            if c in s.pist: fac[i] = s.fac[(f // len(s.fac) ** j) % len(s.fac)]; j += 1; pist.append(i)
        return cells, labs, fac, (pist[t] if pist else None)

    def pruned(s, idx):
        """True if the native prune mixed_facing drops idx (all pistons face the same way, 0 or 1 piston included)."""
        fac = [f for f in s.decode(idx)[2] if f]
        return s.mixed and len(set(fac)) <= 1

    def encode(s, blocks, trig):
        """inverse of decode: blocks = [(x, y, z, code, facing or None)] (any translation), trig = (x, y, z) of the updated piston or None."""
        cells = norm([b[:3] for b in blocks]); mn = [min(b[i] for b in blocks) for i in range(3)]
        rel = {(b[0] - mn[0], b[1] - mn[1], b[2] - mn[2]): b for b in blocks}; labs = tuple(rel[c][3] for c in cells)
        for k, sec in enumerate(s.secs):
            if sec["n"] != len(cells) or labs not in sec["labs"]: continue
            pl = s.place[sec["n"]].index(cells); lb = sec["labs"].index(labs)
            f, j, t = 0, 0, 0; tr = None if trig is None else tuple(trig[i] - mn[i] for i in range(3))
            for c in cells:
                if rel[c][3] in s.pist:
                    f += s.fac.index(rel[c][4]) * len(s.fac) ** j
                    if c == tr: t = j
                    j += 1
            return s.off[k] + ((pl * sec["nl"] + lb) * sec["nf"] + f) * sec["nt"] + t
        raise ValueError("state not in this run (block counts, components or size)")

    def state(s, idx, origin=(0, 0, 0)):
        """[(x, y, z, block state)] (origin + world-relative coords) + trigger position: the placement centred in the world box."""
        cells, labs, fac, t = s.decode(idx)
        ext = [max(c[i] for c in cells) + 1 for i in range(3)]
        off = [origin[i] + (s.size[i] - ext[i]) // 2 for i in range(3)]
        out = []
        for i, (c, code) in enumerate(zip(cells, labs)):
            st = s.blocks[code]
            if code in s.pist: st = f"{base_name(st)}[facing={fac[i]},extended=false]"
            out.append((c[0] + off[0], c[1] + off[1], c[2] + off[2], st))
        trig = None if t is None else tuple(cells[t][i] + off[i] for i in range(3))
        return out, trig

    def tokens(s, idx):
        """state as text tokens: one per cell 'xyz' (hex, relative to the min corner) + code + '/' + facing initial; last 'T<k>' (k-th piston updated)."""
        cells, labs, fac, t = s.decode(idx); tk = []; j = -1
        for i, ((x, y, z), c) in enumerate(zip(cells, labs)):
            tk.append(f"{x:x}{y:x}{z:x}{c}" + (f"/{fac[i][0]}" if fac[i] else ""))
        pist = [i for i in range(len(cells)) if fac[i]]
        return tk + [f"T{pist.index(t)}" if t is not None else "T-"]

    def from_tokens(s, tk):
        bl, trig, pist = [], None, []
        for x in tk[:-1]:
            code, _, f = x[3:].partition("/"); p = (int(x[0], 16), int(x[1], 16), int(x[2], 16))
            bl.append((*p, code, {fi[0]: fi for fi in FACINGS}[f] if f else None))
        cells = sorted(b[:3] for b in bl); pist = [c for c in cells if next(b for b in bl if b[:3] == c)[3] in s.pist]
        if tk[-1] != "T-": trig = pist[int(tk[-1][1:])]
        return s.encode(bl, trig)


def table_of(c):
    """Table of a resolved run with geometry kind 'shapes' (cached on disk; generation can take minutes for components >= 2)."""
    g = c["geometry"]; w = c.get("world") or {}
    return Table(c["budget"], c["blocks"], int(g.get("components", 1)), int(g.get("gap", 1)), w.get("size", [16, 16, 16]), g.get("sizes", "up_to"),
                 g.get("facings"), "mixed_facing" in c.get("prune", []))


def cached(c):
    """the run's table is already on disk (or cheap: one component)."""
    g = c["geometry"]; w = c.get("world") or {}
    key = json.dumps([dict(c["budget"]), {k: c["blocks"][k] for k in c["budget"]}, int(g.get("components", 1)), int(g.get("gap", 1)),
                                                list(w.get("size", [16, 16, 16])), g.get("sizes", "up_to"), list(g.get("facings") or FACINGS),
                                                "mixed_facing" in c.get("prune", [])], sort_keys=True)
    return int(g.get("components", 1)) == 1 or os.path.exists(os.path.join(CACHE, hashlib.sha256(key.encode()).hexdigest()[:16] + ".bin"))


if __name__ == "__main__":
    import sys, time
    if len(sys.argv) == 4 and sys.argv[1] == "--gen":   # shapes.py --gen problem.toml RUN: build (and cache) the run's table
        sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import problems
        t = time.time(); tab = table_of(problems.load(sys.argv[2]).runs[int(sys.argv[3])])
        print(f"run {sys.argv[3]}: {len(tab.secs)} sections, {sum(len(p) for p in tab.place.values()):,} placements, raw {tab.total:,} ({time.time() - t:.0f} s) -> {tab.path}")
    else:
        for n in range(1, 9):
            t = time.time(); print(n, len(polycubes(n)), f"{time.time() - t:.1f}s", flush=True)
