"""Post analysis of brute-force results (geometry `cube`): collapse a selection of flying machines into IRREDUCIBLE equivalence classes.
Qt-free (the GUI tab is posttab.py). Simulator: the C runner `ai/flat/c/umpost` (drv_post.c, the cube search's engine), which tries EVERY trigger
of a block set: a block update to each block, a fire of each observer, a 1-gt redstone-block pulse in each air cell next to the set.

Terms
  block set   : the blocks of a result (no trigger), up to translation and the east-west mirror (facings swapped, terracotta / trapdoor kept); the
                north-south mirror only with ns=True (not exact: it is not an engine symmetry for fire / pulse starts, 262 of 1041 known flying sets differ).
                The engine is ASSUMED invariant under translation and the east-west mirror (checked on the 1041 flying sets of cubic_force_lazy run 6, all trigger kinds).
  behaviour   : (period p, displacement v over one period) of a flying run. The pre-period (t0) is ignored.
  node        : (block set, p, v) such that SOME trigger makes the block set fly with (p, v). Results with the same blocks and different triggers
                but the same (p, v) are the same node (trigger grouping).
  removal     : node (S, p, v) -> (S - b, p, v) when S without block b still flies with the SAME (p, v) under some trigger (b is useless).
                Different (p, v) after the removal = no edge. Removal targets are analysed in turn (removal + replacement), so chains reduce fully.
  replacement : node (S, p, v) ~ (S with b := c, p, v) for every other code c of the alphabet that keeps the same (p, v) under some trigger
                (b's function is not used: e.g. cargo). One step only from each analysed node (the replaced set is not replaced again).
  irreducible : a node without removal edge (replacement targets that were not analysed get the removal test too).
  class       : irreducible nodes merged by the replacement links between irreducible nodes (union-find). A result belongs to EVERY class
                reached by removal edges from its OWN node (a machine with two useless blocks can reduce in two ways). A replacement partner's
                reductions are not inherited (the replaced block could take over a function, e.g. glass -> observer makes the old observer
                useless). Representative = the member with the most sandstone.
  same cycle  : (second filter) two irreducible nodes whose runs end in the SAME periodic cycle are one machine (one just passes through the
                other's state after a pre-period: the 'constructing' phase). Exact: umpost gives every flying run a cycle id = the smallest
                snapshot hash (um_classify's order-independent state hash, translation-free) over the cycle's states; equal ids = same cycle.
                A node's ids cover its own frame and its mirror images (cube). A 64-bit hash collision would merge two cycles wrongly [H, ~2^-64].
Geometries: `cube` (east-west mirror; north-south optional) and `shapes` (two_way_44; the search uses translation only, so NO mirror
merge: a north flier and its south-flying mirror stay two classes; piston labels carry the facing: p/n = piston north, sp/s = sticky south).
Everything is exact simulation of the model's engine (no heuristic); the only assumptions are the symmetries above and tmax (no repeat
within tmax gt = not flying)."""
import json, os, hashlib, resource, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE)); sys.path.insert(0, str(HERE.parent / "tools"))
import cube, problems, shapes

UMPOST = HERE.parents[1] / "flat/c/umpost"
KIND = {"u": "update", "f": "fire", "p": "pulse"}
PIECE = 48   # block sets per umpost call


def supported(prob, runs):
    """None if the post analysis can run on these runs of the problem, else the reason."""
    if not UMPOST.exists(): return f"C runner missing: {UMPOST} (cd ai/flat/c && ./build.sh)"
    for r in runs:
        c = prob.runs.get(r)
        if c is None: return f"run {r} is not in the problem config"
        if c["geometry"].get("kind") != "cube" and c["geometry"].get("encoding") != "shapes": return f"run {r}: geometry {c['geometry'].get('kind')}: only `cube` and `shapes` have a post-analysis runner (umpost)"
    if len({prob.runs[r]["geometry"].get("kind") == "cube" for r in runs}) > 1: return "the selected runs mix cube and shapes geometry"
    return None


class Ctx:
    """the problem's block codes and world of the selected runs (they must share the world box, origin and tmax)."""
    def __init__(s, prob, runs, ns=False):
        c0 = prob.runs[runs[0]]
        for r in runs[1:]:
            c = prob.runs[r]
            if (c.get("world"), c["origin"], c["win"].get("tmax")) != (c0.get("world"), c0["origin"], c0["win"].get("tmax")): raise ValueError(f"runs {runs[0]} and {r} differ in world / origin / tmax")
        s.cube = c0["geometry"].get("kind") == "cube"; s.blocks = {}
        for r in runs:
            c = prob.runs[r]
            if s.cube: s.blocks.update(c["blocks"])
            else:   # shapes: a piston code has one label per allowed facing: 'p/n' = piston facing north (the search's token form)
                for a, b in c["blocks"].items():
                    base = shapes.base_name(b)
                    if base in shapes.PISTONS:
                        for f in c["geometry"].get("facings") or shapes.FACINGS: s.blocks[f"{a}/{f[0]}"] = f"{base}[facing={f},extended=false]"
                    else: s.blocks[a] = b
        s.codes = sorted(s.blocks); s.pack = {a: cube.pack(b) for a, b in s.blocks.items()}
        w = c0.get("world") or {}; s.ws = list(w.get("size", [16, 16, 16])); s.wo = [c0["origin"][i] + list(w.get("at", [-8, -8, -8]))[i] for i in range(3)]
        s.tmax = int(c0["win"].get("tmax", 400))
        by = {b: a for a, b in s.blocks.items()}
        def swap(a, x, y):
            b = s.blocks[a]
            if f"facing={x}" in b: b = b.replace(f"facing={x}", f"facing={y}")
            elif f"facing={y}" in b: b = b.replace(f"facing={y}", f"facing={x}")
            return by.get(b, a)   # not in the alphabet (terracotta / trapdoor: one orientation): kept, as the search's mirror
        s.mx = {a: swap(a, "east", "west") for a in s.codes}; s.mz = {a: swap(a, "north", "south") for a in s.codes}
        # mirror group: cube = east-west always; the north-south mirror only with ns=True: it is NOT an engine symmetry for fire / pulse starts (262 of 1041
        # known flying sets differ under it; update starts: 0), and the analysis tries every trigger. shapes: translation only (the search's own assumption)
        s.groups = ([0, 1, 2, 3] if ns else [0, 1]) if s.cube else [0]
        s.sand = next((a for a, b in s.blocks.items() if b == "sandstone"), None)

    def parse(s, t):
        """DB tower -> (cells [(x, y, z, label)], update trigger cell). cube: 'xyzcode ... .T<k>' (k-th cell); shapes: hex xyz + 'code[/f]', T<k> = k-th piston."""
        tk = t.split("."); cells = [(int(x[0], 16), int(x[1], 16), int(x[2], 16), x[3:]) for x in tk if not x.startswith("T")]
        if tk[-1] == "T-": return cells, None
        k = int(tk[-1][1:])
        if not s.cube: cells_p = [c for c in cells if "/" in c[3]]; return cells, cells_p[k][:3]
        return cells, cells[k][:3]

    # ---- block sets: tuple of (x, y, z, code) sorted by cell number (z, y, x), translated to the min corner
    def images(s, cells):
        """the 4 mirror images of a block set: [(g, key)] (g bit 0 = east-west, bit 1 = north-south mirror)"""
        mn = [min(c[i] for c in cells) for i in range(3)]; t = [(x - mn[0], y - mn[1], z - mn[2], a) for x, y, z, a in cells]
        ex, ez = max(c[0] for c in t), max(c[2] for c in t); out = []
        for g in s.groups:
            u = [((ex - x) if g & 1 else x, y, (ez - z) if g & 2 else z, s.mz[s.mx[a] if g & 1 else a] if g & 2 else (s.mx[a] if g & 1 else a)) for x, y, z, a in t]
            out.append((g, tuple(sorted(u, key=lambda c: (c[2], c[1], c[0], c[3])))))
        return out, mn, ex, ez

    def canon(s, cells):
        """-> (key, g, f) : canonical block set, its mirror g, and f mapping a point of `cells`' frame into the key's frame"""
        im, mn, ex, ez = s.images(cells); g, key = min(im, key=lambda x: x[1])
        f = lambda p, g=g: (((ex - (p[0] - mn[0])) if g & 1 else p[0] - mn[0]), p[1] - mn[1], ((ez - (p[2] - mn[2])) if g & 2 else p[2] - mn[2]))
        return key, g, f

    @staticmethod
    def vmap(v, g): return (-v[0] if g & 1 else v[0], v[1], -v[2] if g & 2 else v[2])

    def node(s, key, p, v):
        """node of (key, p, v): key canonical, v in key's frame; symmetric keys: the smallest v over the stabilisers"""
        im, _, _, _ = s.images(key)
        return (key, p, min(s.vmap(v, g) for g, k in im if k == key))

    def line(s, key): return f"{len(key)} " + " ".join(f"{x} {y} {z} {s.pack[a]}" for x, y, z, a in key)


def tower(key): return ".".join(f"{x:x}{y:x}{z:x}{a}" for x, y, z, a in key)


class Runner:
    """umpost on many block sets, in parallel pieces; caches F[key] = [(kind, (x, y, z), p, v, cycle id)] (flying triggers, key's frame)."""
    def __init__(s, ctx, workers, progress, stop):
        s.ctx, s.workers, s.progress, s.stop = ctx, max(1, workers), progress, stop; s.F = {}; s.nsets = 0; s.ntrig = 0
    def one(s, keys):
        if s.stop(): return []
        r = subprocess.run(["nice", "-n", "10", str(UMPOST), str(s.ctx.tmax), *map(str, s.ctx.wo), *map(str, s.ctx.ws)],
                           input="".join(s.ctx.line(k) + "\n" for k in keys), capture_output=True, text=True)
        if r.returncode: raise RuntimeError("umpost failed: " + r.stderr[-300:])
        out = []
        for k, l in zip(keys, r.stdout.splitlines()):
            if l.startswith("ERR"): raise RuntimeError(f"umpost refused block set {tower(k)}")
            w = l.split(); tried, nf = int(w[0]), int(w[1]); fl = []
            for i in range(nf):
                q = w[2 + 9 * i: 11 + 9 * i]
                fl.append((q[0], (int(q[1]), int(q[2]), int(q[3])), int(q[4]), (int(q[5]), int(q[6]), int(q[7])), q[8]))
            out.append((k, tried, fl))
        return out
    def need(s, keys, phase):
        todo = sorted({k for k in keys if k not in s.F}); done = 0
        pcs = [todo[i:i + PIECE] for i in range(0, len(todo), PIECE)]
        with ThreadPoolExecutor(s.workers) as ex:
            for res in ex.map(s.one, pcs):
                for k, tried, fl in res: s.F[k] = fl; s.ntrig += tried
                done += len(res); s.nsets += len(res); s.progress(phase, done, len(todo))
        if s.stop(): raise InterruptedError("stopped")
    def flies(s, key):
        """nodes of block set key"""
        return {s.ctx.node(key, p, v) for _, _, p, v, _ in s.F[key]}


def analyse(prob, rows, workers=None, remove=True, replace=True, cycle=True, ns=False, progress=lambda *a: None, stop=lambda: False):
    """rows: results (dicts with run, idx, tower) -> analysis dict (JSON-serialisable): classes, results, stats."""
    t0 = time.time(); ru0 = resource.getrusage(resource.RUSAGE_CHILDREN)
    runs = sorted({r["run"] for r in rows}); why = supported(prob, runs)
    if why: raise ValueError(why)
    ctx = Ctx(prob, runs, ns); R = Runner(ctx, workers or max(1, (os.cpu_count() or 2) - 1), progress, stop)
    # 1. the selected results -> nodes (their own trigger: the update of the T cell)
    start = []
    for r in rows:
        cells, tc = ctx.parse(r["tower"]); key, g, f = ctx.canon(cells); start.append((r, key, f(tc) if tc else None))
    R.need([k for _, k, _ in start], "results")
    res, nodes0, bad = [], set(), 0
    for r, key, tc in start:
        kd = "f" if prob.runs[r["run"]].get("trigger", {}).get("kind") == "fire" else "u"   # the search's own trigger: update of a piston / fire of an observer
        hit = [(p, v) for k, at, p, v, _ in R.F[key] if k == kd and at == tc]
        n = ctx.node(key, *hit[0]) if hit else None
        if n is None: bad += 1
        else: nodes0.add(n)
        res.append({"run": r["run"], "idx": r["idx"], "tower": r["tower"], "node": n})
    # 2. removal / replacement graph
    edges, links, expanded = {}, [], set(); queue = set(nodes0); level = 0
    while queue:
        lv = sorted(queue - expanded); cand = []
        for n in lv:
            key, p, v = n
            for i, b in enumerate(key):
                if remove and len(key) > 1:
                    k2, g, _ = ctx.canon(key[:i] + key[i + 1:]); cand.append((n, "rm", i, None, k2, ctx.vmap(v, g)))
                if replace:
                    for c in ctx.codes:
                        if c != b[3]: k2, g, _ = ctx.canon(key[:i] + ((b[0], b[1], b[2], c),) + key[i + 1:]); cand.append((n, "rp", i, c, k2, ctx.vmap(v, g)))
        R.need([c[4] for c in cand], f"level {level}: {len(lv)} nodes")
        nxt = set()
        for n, kind, i, c, k2, v2 in cand:
            t = ctx.node(k2, n[1], v2)
            if t not in R.flies(k2): continue
            if kind == "rm": edges.setdefault(n, set()).add(t); nxt.add(t)
            else: links.append((n, t, i, c))
        expanded |= set(lv); queue = nxt - expanded; level += 1
    # 3. irreducible nodes = no removal edge. Replacement targets that were not analysed get the removal test only (reducible or not).
    tgt = sorted({t for _, t, _, _ in links} - expanded); cand = []
    for n in tgt:
        key, p, v = n
        for i in range(len(key) if remove and len(key) > 1 else 0):
            k2, g, _ = ctx.canon(key[:i] + key[i + 1:]); cand.append((n, k2, ctx.vmap(v, g)))
    R.need([c[1] for c in cand], "replacement targets")
    red = {n for n, k2, v2 in cand if ctx.node(k2, n[1], v2) in R.flies(k2)} | set(edges)
    irr = (expanded | set(tgt)) - red
    # classes: irreducible nodes merged by replacement links between irreducible nodes (union-find). Removal edges are followed from each
    # result's OWN node (a replacement partner's reductions are not inherited: the replaced block could take over a function).
    uf = {n: n for n in irr}
    def find(x):
        while uf[x] != x: uf[x] = uf[uf[x]]; x = uf[x]
        return x
    for a, b, _, _ in links:
        if a in irr and b in irr: ra, rb = find(a), find(b); uf[ra] = rb
    # same-cycle merge: two irreducible nodes whose runs end in the same periodic cycle (same snapshot, up to translation and the search's
    # mirrors) are one machine: one only differs by a pre-period (it passes through the other's state). Cycle id = umpost's `cyc` (smallest
    # snapshot hash of the cycle); a node carries the ids of its own frame and of its mirror images.
    ncyc = 0
    if cycle:
        irl = sorted(irr); img = {}
        for n in irl:
            im, _, _, _ = ctx.images(n[0]); img[n] = [(g, k) for g, k in im if g != 0 and k != n[0]]
        R.need([k for n in irl for _, k in img[n]], "cycle test")
        owner = {}
        for n in irl:
            key, p, v = n; hs = {h for _, _, pp, vv, h in R.F[key] if ctx.node(key, pp, vv) == n}
            for g, k in img[n]: hs |= {h for _, _, pp, vv, h in R.F[k] if pp == p and vv == ctx.vmap(v, g)}
            for h in hs:
                m = owner.setdefault(h, n)
                if find(m) != find(n): uf[find(m)] = find(n); ncyc += 1
    comps = {}
    for n in irr: comps.setdefault(find(n), []).append(n)
    memo = {}
    def sinks(n):
        if n not in memo: memo[n] = frozenset().union(*(sinks(t) for t in edges[n])) if n in edges else frozenset([find(n)])
        return memo[n]
    cls = {}
    for x in res:
        if x["node"] is not None: x["sinks"] = sinks(x["node"])
    used = sorted({c for x in res if x["node"] is not None for c in x["sinks"]}, key=lambda c: (len(c[0]), -sum(1 for x in res if x["node"] is not None and c in x["sinks"]), c))
    dbn = {x["node"] for x in res if x["node"] is not None}
    for i, c in enumerate(used): cls[c] = i
    # representatives: most sandstone, then from the selection, then analysed, then smallest key
    out = []
    for c in used:
        mem = comps[c]
        rep = min(mem, key=lambda n: (-sum(b[3] == ctx.sand for b in n[0]), n not in dbn, n not in expanded, n))
        out.append({"id": cls[c], "rep": rep, "members": mem})
    # per-cell accepted codes of each representative (one replacement step; information only)
    probe = [(o, i, c, *ctx.canon(o["rep"][0][:i] + ((b[0], b[1], b[2], c),) + o["rep"][0][i + 1:])[:2]) for o in out for i, b in enumerate(o["rep"][0]) for c in ctx.codes if c != b[3]]
    if replace: R.need([p[3] for p in probe], "representatives")
    acc = {}
    for o, i, c, k2, g in probe if replace else []:
        if ctx.node(k2, o["rep"][1], ctx.vmap(o["rep"][2], g)) in R.flies(k2): acc.setdefault((o["id"], i), []).append(c)
    classes = []
    for o in out:
        rep = o["rep"]; key, p, v = rep; c = next(k for k, i in cls.items() if i == o["id"])
        mem_res = [j for j, x in enumerate(res) if x["node"] is not None and c in x["sinks"]]
        trig = [(k, at) for k, at, pp, vv, _ in R.F[key] if ctx.node(key, pp, vv) == rep]
        classes.append({"id": o["id"], "blocks": len(key), "p": p, "v": list(v), "rep": tower(key),
                        "rep_trigger": [KIND[trig[0][0]], *trig[0][1]] if trig else None, "rep_triggers": sorted({f"{KIND[k]} {x} {y} {z}" for k, (x, y, z) in trig}),
                        "accepts": {str(i): sorted(acc.get((o["id"], i), [])) for i in range(len(key)) if acc.get((o["id"], i))},
                        "members": sorted(tower(n[0]) + f" p={n[1]} v={','.join(map(str, n[2]))}" for n in o["members"]),
                        "n_members": len(o["members"]), "n_db_members": sum(n in dbn for n in o["members"]),
                        "results": mem_res, "unique": sum(1 for j in mem_res if len(res[j]["sinks"]) == 1)})
    ru = resource.getrusage(resource.RUSAGE_CHILDREN)
    results = [{"run": x["run"], "idx": x["idx"], "tower": x["tower"], "classes": sorted(cls[c] for c in x["sinks"]) if x["node"] is not None else [],
                "node": (tower(x["node"][0]) + f" p={x['node'][1]} v={','.join(map(str, x['node'][2]))}") if x["node"] is not None else None} for x in res]
    return {"format": "um-bf-post/1", "problem": prob.name, "runs": runs, "n_results": len(rows), "not_reproduced": bad,
            "options": {"remove": remove, "replace": replace, "cycle": cycle, "ns_mirror": ns, "tmax": ctx.tmax}, "classes": classes, "results": results,
            "stats": {"nodes": len(expanded | set(tgt)), "irreducible": len(irr), "cycle_merges": ncyc, "analysed": len(expanded), "removal_edges": sum(len(t) for t in edges.values()), "replacement_links": len(links),
                      "components": len(comps), "block_sets_simulated": R.nsets, "trigger_runs": R.ntrig, "wall_s": round(time.time() - t0, 1),
                      "cpu_s": round(ru.ru_utime + ru.ru_stime - ru0.ru_utime - ru0.ru_stime, 1), "workers": R.workers}}


# ---- saved analyses: <db folder>/post/<db stem>__<selection hash>.json
def save_dir(db): return os.path.join(os.path.dirname(os.path.abspath(db)), "post")


def save(db, sel, a):
    a = {**a, "db": os.path.abspath(db), "selection": sel, "saved": time.strftime("%Y-%m-%d %H:%M:%S")}
    h = hashlib.sha256(json.dumps([sel, a["options"]], sort_keys=True).encode()).hexdigest()[:10]
    d = save_dir(db); os.makedirs(d, exist_ok=True); f = os.path.join(d, f"{Path(db).stem}__{h}.json")
    tmp = f + ".tmp"; json.dump(a, open(tmp, "w")); os.replace(tmp, f); return f


def saved(db):
    d = save_dir(db)
    if not os.path.isdir(d): return []
    return sorted((os.path.join(d, f) for f in os.listdir(d) if f.startswith(Path(db).stem + "__") and f.endswith(".json")), key=os.path.getmtime, reverse=True)


def world_of(prob, run, cells, trig):   # cells labelled as in the db tower (cube: code; shapes: code[/facing])
    """(blocks in world coords [(x, y, z, name, props)], umtest trigger line) of a block set in local coords (search's placement)."""
    c = prob.runs[run]; w = c.get("world") or {}; ws = list(w.get("size", [16, 16, 16])); at = list(w.get("at", [-8, -8, -8])); o = c["origin"]
    mn = [min(b[i] for b in cells) for i in range(3)]; ex = [max(b[i] for b in cells) - mn[i] + 1 for i in range(3)]
    off = [o[i] + at[i] + (ws[i] - ex[i]) // 2 - mn[i] for i in range(3)]
    lab = Ctx(prob, [run]).blocks
    blocks = [(x + off[0], y + off[1], z + off[2], *problems.parse_block(lab[a])) for x, y, z, a in cells]
    k, x, y, z = trig
    return blocks, f"{k} {x + off[0]} {y + off[1]} {z + off[2]}"


def test_of(prob, run, cells, trig):
    """(blocks relative to the run's origin, origin, scenario trigger dict) of a block set: for Add as test (gui.add_state_test)."""
    blocks, tl = world_of(prob, run, cells, trig); o = prob.runs[run]["origin"]; k, x, y, z = tl.split()
    return [(bx - o[0], by - o[1], bz - o[2], n, pr) for bx, by, bz, n, pr in blocks], list(o), {"x": int(x) - o[0], "y": int(y) - o[1], "z": int(z) - o[2], "kind": k}


def parse_rep(t):
    return [(int(x[0], 16), int(x[1], 16), int(x[2], 16), x[3:]) for x in t.split(".")]


if __name__ == "__main__":   # headless: python3 postanalysis.py problem.toml run [limit]
    import argparse, resultstab
    ap = argparse.ArgumentParser(); ap.add_argument("problem"); ap.add_argument("run", type=int); ap.add_argument("--limit", type=int, default=200000)
    ap.add_argument("--workers", type=int); ap.add_argument("--no-replace", action="store_true"); ap.add_argument("--ns", action="store_true", help="also merge north-south mirror images (not exact for fire / pulse starts)"); ap.add_argument("--save", action="store_true")
    a = ap.parse_args(); prob = problems.load(a.problem); con = problems.connect(prob.db)
    rows, _ = resultstab.query(con, prob, a.run, "flying machine", None, None, "", "index", a.limit); con.close()
    r = analyse(prob, rows, a.workers, replace=not a.no_replace, ns=a.ns, progress=lambda ph, d, n: print(f"\r{ph}: {d}/{n}   ", end="", file=sys.stderr))
    print(file=sys.stderr); print(json.dumps(r["stats"]), r["n_results"], "results ->", len(r["classes"]), "classes, not reproduced", r["not_reproduced"])
    for c in r["classes"][:40]: print(c["id"], c["blocks"], c["p"], c["v"], c["rep"], "results", len(c["results"]), "unique", c["unique"], "members", c["n_members"], c["accepts"])
    if a.save: print(save(prob.db, {"run": a.run, "outcome": "flying machine", "limit": a.limit}, r))
