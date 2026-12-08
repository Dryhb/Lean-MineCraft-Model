"""Brute-force Problem configs (problem/<name>/problem.toml, format um-bf-problem/1) and candidate extraction.
Qt-free (used by the GUI's "BF extract" tab, testable headless).

load(path)            -> Problem: resolved runs (defaults <- extends chain <- run), block states parsed
Problem.state(run, i) -> fully built State of raw index i: constant blocks + tower, relative to the run's origin
select(...)           -> candidates from a results DB (pinhole.py schema: runs / chunks / special)
write_extract(...)    -> small shareable JSON (format um-bf-extract/1)
validate(raw, dir)    -> [(level, where, message)] for the editor ("BF problems" tab); dumps(raw) -> TOML text
ENGINES               -> simulator registry: which engine can run which resolved run config; protocol engines run through bfdriver.py
"""
import copy, hashlib, json, os, random, re, shutil, sqlite3, sys, time, tomllib, zlib
sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "tools"))
import chunkz
import decode   # MC block name/props -> Lean engine line; raises decode.Unsupported outside the model's block set

PROBLEMS = os.path.join(os.path.dirname(os.path.abspath(__file__)), "problem")
ROOT = os.path.normpath(os.path.join(PROBLEMS, "..", "..", "..", ".."))   # repository root (Ultimate_Model)
EXTRACT_FORMAT = "um-bf-extract/1"


def parse_block(s):
    """'observer[facing=down]' -> ('observer', {'facing': 'down'})"""
    m = re.fullmatch(r"\s*([a-z0-9_:]+)\s*(?:\[(.*)\])?\s*", s)
    if not m: raise ValueError(f"bad block state {s!r}")
    props = dict(kv.split("=", 1) for kv in m.group(2).split(",")) if m.group(2) else {}
    return m.group(1), {k.strip(): v.strip() for k, v in props.items()}


def merge(a, b):
    """b over a; tables merged key by key, everything else replaced."""
    out = dict(a)
    for k, v in b.items(): out[k] = merge(out[k], v) if isinstance(v, dict) and isinstance(out.get(k), dict) else v
    return out


def problem_files():
    return sorted(os.path.join(PROBLEMS, d, "problem.toml") for d in os.listdir(PROBLEMS) if os.path.exists(os.path.join(PROBLEMS, d, "problem.toml"))) if os.path.isdir(PROBLEMS) else []


class Problem:
    def __init__(s, path, raw=None):
        """raw: an already parsed (possibly edited, unsaved) config; else the file is read."""
        s.path = os.path.abspath(path); s.dir = os.path.dirname(s.path)
        if raw is None:
            with open(path, "rb") as f: raw = tomllib.load(f)
        s.raw = copy.deepcopy(raw)
        s.info = s.raw.get("problem", {}); s.name = s.info.get("name", os.path.basename(s.dir))
        s.results = s.raw.get("results", {}); s.codes = dict(s.results.get("codes", {}))
        if "win" not in s.codes and 254 not in s.codes.values(): s.codes["win"] = 254   # win-condition rows of the generic driver (table special)
        own = {r["id"]: r for r in s.raw.get("run", [])}
        if len(own) != len(s.raw.get("run", [])): raise ValueError("duplicate run id")
        s.runs = {}
        def res(i, seen=()):
            if i in s.runs: return s.runs[i]
            if i in seen: raise ValueError(f"extends cycle at run {i}")
            if i not in own: raise ValueError(f"unknown run {i}")
            r = own[i]; base = {k: v for k, v in res(r["extends"], seen + (i,)).items() if not k.endswith("_note")} if "extends" in r else s.raw.get("defaults", {})
            c = merge(base, r); c["id"] = i; c.pop("extends", None)
            for d in c.get("depends", []):
                if d not in own: raise ValueError(f"run {i} depends on unknown run {d}")
            s.runs[i] = c; return c
        for i in own: res(i)
        for i, c in s.runs.items():   # checks + parsed forms
            alpha = s.raw.get("alphabets", {}).get(c.get("alphabet_set"), {})
            miss = [a for a in c.get("alphabet", []) + c.get("new", []) if a not in alpha]
            if miss: raise ValueError(f"run {i}: codes {miss} not in alphabet set {c.get('alphabet_set')}")
            unk = [p for p in c.get("prune", []) if p not in s.raw.get("prunes", {})]
            if unk: raise ValueError(f"run {i}: unknown prunes {unk}")
            c["blocks"] = {a: alpha[a] for a in c["alphabet"]}
            bad = [a for a in c.get("budget", {}) if a not in c["alphabet"]]
            if bad: raise ValueError(f"run {i}: budget codes {bad} not in the alphabet")
        s._tabs = {}

    def table(s, run):
        """shapes.Table of a run with geometry shapes (cached)."""
        if run not in s._tabs:
            import cube, shapes
            s._tabs[run] = (cube if s.runs[run]["geometry"].get("kind") == "cube" else shapes).table_of(s.runs[run])
        return s._tabs[run]

    def world_at(s, run):
        """world-box corner relative to origin (shapes centre the placement in it)."""
        return list((s.runs[run].get("world") or {}).get("at", [-8, -8, -8]))

    @property
    def db(s):
        return os.path.normpath(os.path.join(s.dir, s.results["db"])) if s.results.get("db") else None

    @property
    def launcher(s):
        """[launcher] with `script` resolved to an absolute path (None if the problem has no launcher)."""
        l = dict(s.raw.get("launcher", {}))
        if not l.get("script"): return None
        l["script"] = os.path.normpath(os.path.join(s.dir, l["script"])); l["option"] = list(l.get("option", [])); return l

    def decode(s, run, idx):
        """raw index -> codes, first slot first. varlen-base-k: length 1..lmax, raw = sum(k^l, l < L) + sum(d[i] k^i);
        fixed-base-k: one digit per slot (air in the alphabet = empty), raw = sum(d[i] k^i)."""
        c = s.runs[run]; enc = c["geometry"].get("encoding"); k = len(c["alphabet"])
        if enc == "shapes": return s.table(run).tokens(idx)
        if enc == "varlen-base-k":
            L, base = 1, 0
            while idx >= base + k ** L: base += k ** L; L += 1
            r = idx - base
        elif enc == "fixed-base-k": L, r = n_slots(c), idx
        else: raise ValueError(f"encoding {enc} not supported")
        if idx < 0 or idx >= raw_space(c): raise ValueError(f"index {idx} outside the raw space of run {run} ({raw_space(c)})")
        d = []
        for _ in range(L): d.append(r % k); r //= k
        return [c["alphabet"][x] for x in d]

    def encode(s, run, codes):
        """codes (first slot first) -> raw index; inverse of decode."""
        c = s.runs[run]; enc = c["geometry"].get("encoding"); k = len(c["alphabet"]); L = len(codes)
        if enc == "shapes": return s.table(run).from_tokens(list(codes))
        bad = [x for x in codes if x not in c["alphabet"]]
        if bad: raise ValueError(f"codes {bad} not in the alphabet {c['alphabet']} of run {run}")
        if enc == "varlen-base-k":
            if not 1 <= L <= n_slots(c): raise ValueError(f"length {L} outside 1..{n_slots(c)}")
            base = sum(k ** l for l in range(1, L))
        elif enc == "fixed-base-k":
            if L != n_slots(c): raise ValueError(f"fixed encoding needs exactly {n_slots(c)} codes")
            base = 0
        else: raise ValueError(f"encoding {enc} not supported")
        return base + sum(c["alphabet"].index(x) * k ** i for i, x in enumerate(codes))

    def slots(s, run, n):
        return slots_of(s.runs[run], n)

    def state(s, run, idx):
        """[(x, y, z, block_id, props)] relative to origin: constant blocks then the tower (air omitted)."""
        c = s.runs[run]
        if c["geometry"].get("encoding") == "shapes":
            st, _ = s.table(run).state(idx, s.world_at(run))
            return [(*b["at"], *parse_block(b["block"])) for b in c.get("constant", [])] + [(x, y, z, *parse_block(b)) for x, y, z, b in st]
        codes = s.decode(run, idx)
        out = [(*b["at"], *parse_block(b["block"])) for b in c.get("constant", [])]
        out += [(*p, *parse_block(c["blocks"][a])) for p, a in zip(s.slots(run, len(codes)), codes)]
        return [b for b in out if b[3] != "air"]

    def trigger_at(s, run, idx):
        """trigger of a state relative to origin: the run's trigger, or for shapes the updated piston -> dict like [trigger]."""
        c = s.runs[run]
        if c["geometry"].get("encoding") != "shapes": return c["trigger"]
        _, t = s.table(run).state(idx, s.world_at(run))
        return {"kind": "fire" if s.runs[run].get("trigger", {}).get("kind") == "fire" else "update", "at": list(t)} if t else None

    def state_cfg(s, run, idx):
        """the run config with the trigger of state idx (geometry shapes: the updated piston; None if it has no piston); else the run's."""
        c = s.runs[run]
        return c if c["geometry"].get("encoding") != "shapes" else {**c, "trigger": s.trigger_at(run, idx)}

    def check_db(s, run, p):
        """differences between this config and a DB `runs.params` (pinhole.py schema) -> list of strings."""
        c = s.runs[run]; bad = []
        if p.get("k") != len(c["alphabet"]): bad.append(f"k {p.get('k')} vs {len(c['alphabet'])}")
        if p.get("lmax") != c.get("lmax"): bad.append(f"lmax {p.get('lmax')} vs {c.get('lmax')}")
        if p.get("tmax") != c["win"].get("tmax"): bad.append(f"tmax {p.get('tmax')} vs {c['win'].get('tmax')}")
        if p.get("y0") != c["origin"][1]: bad.append(f"y0 {p.get('y0')} vs origin y {c['origin'][1]}")
        if "new" in p and [c["alphabet"][i] for i in p["new"]] != c.get("new"): bad.append(f"new {p['new']} vs {c.get('new')}")
        return bad


def load(path): return Problem(path)


# ---------------------------------------------------------------- run semantics (Qt-free)
GEOMETRIES = {"column": "slot i = start + i*dir (a 1D line, e.g. a pin-hole tower)", "cells": "explicit list of slot coordinates `cells` (any volume shape), filled in order",
              "shapes": "free 3D placements of the [budget] blocks: `components` face-connected parts (1 = polycubes), linked within `gap` air cells "
                        "seen along x or z, centred in the [world] box; pistons take all 6 facings; trigger = an update to one piston (bruteforce/shapes.py)",
              "cube": "`count` blocks (any codes of the alphabet, no air) in any cells of a `size`^3 cube centred in the [world] box (not nec. connected); "
                      "trigger = an update to one piston (bruteforce/cube.py, driver drv_cube.c)"}
ENCODINGS = {"varlen-base-k": "towers of length 1..lmax (index also encodes the length)", "fixed-base-k": "one digit per slot (put air in the alphabet for empty slots)",
             "shapes": "section (sub-budget) + placement + labelling + facings + trigger piston (bruteforce/shapes.py; only for geometry shapes)"}
WORLD = "world box: blocks must stay in [origin + at, origin + at + size); leaving it ends the state (outcome out_of_world). Absent = unrestricted."
BUDGET = "max number of blocks per alphabet code (codes absent = unlimited). geometry shapes: the blocks to place (every sub-multiset with sizes = up_to)"
PER_STATE = ("piston", "observer")   # trigger `at` values chosen per state (cube / shapes: the updated piston, or for kind fire the observer that fires)
TRIGGERS = {"pulse": "block (redstone_block) placed before tick 1, removed after tick 1 (umtest `pulse x y z`)",
            "fire": "the observer at `at` fires (existing or imaginary observer) (umtest `fire x y z`)",
            "update": "a block update is delivered to the block at `at` (umtest `update x y z`)",
            "poke": "`block` is placed at `at` before tick 1 and stays (umtest `poke x y z block`)"}
WINS = {"flying": "the state repeats shifted (flying machine): exact snapshot compare, hash prefilter",
        "dead": "keep the towers that die (steady dead state) after >= `min_gt` gt",
        "custom": "Python predicate `hook = hooks.module:function(record) -> bool`, called by the generic driver on every simulated state (see hooks/__init__.py)"}
RECORDS = {"gt": "gt until dead (one byte per raw index)", "period": "period p of flying machines / loops", "t0": "first tick of the period",
           "velocity": "v = dx,dy,dz per period", "zt": "0-tick count", "trace": "full trace of winning states (generic driver: table traces, at most win.trace_limit per run)", "runtime": "CPU ms per batch"}
PLACEMENTS = {"silent": "blocks placed as listed, no initial block updates / observer pulses"}
SEMANTIC = ("origin", "placement", "constant", "trigger", "win", "geometry", "alphabet_set", "alphabet", "blocks", "new", "depends", "lmax", "prune", "model", "world", "budget")
# block picker: the model's block set (MODEL_VERSION; tools/decode.py is the engine's own list) with each property's values (first = default)
DIRS = ["north", "east", "south", "west", "up", "down"]
BLOCK_PROPS = {"air": {}, "sandstone": {}, "glass": {}, "redstone_block": {}, "slime_block": {}, "honey_block": {},
               "cyan_glazed_terracotta": {"facing": DIRS[:4]}, "observer": {"facing": ["south"] + [d for d in DIRS if d != "south"], "powered": ["false", "true"]},
               "note_block": {"instrument": ["harp", "basedrum", "snare", "hat", "bass", "flute", "bell", "guitar", "chime", "xylophone"], "note": [str(i) for i in range(25)], "powered": ["false", "true"]},
               "redstone_lamp": {"lit": ["false", "true"]}, "piston": {"facing": ["north"] + DIRS[1:], "extended": ["false", "true"]},
               "sticky_piston": {"facing": ["north"] + DIRS[1:], "extended": ["false", "true"]},
               "iron_trapdoor": {"facing": DIRS[:4], "half": ["bottom", "top"], "open": ["false", "true"], "powered": ["false", "true"]}}


def block_ok(st):
    """None if `st` is a block state of the model, else the reason."""
    try: n, p = parse_block(st)
    except ValueError as e: return str(e)
    if n == "air": return None
    try: decode.block(n, p)
    except decode.Unsupported as e: return str(e)
    bad = [f"{k}={v}" for k, v in p.items() if k not in BLOCK_PROPS.get(n, {}) or v not in BLOCK_PROPS[n][k]]
    return f"unknown properties {bad} for {n}" if bad else None


def n_slots(c):
    g = c["geometry"]
    if g.get("kind") == "shapes": return sum(c.get("budget", {}).values())
    if g.get("kind") == "cube": return int(g.get("count", 0))
    if g.get("kind") == "column": return int(c.get("lmax", 0))
    if g.get("kind") == "cells": return len(g.get("cells", []))
    raise ValueError(f"geometry {g.get('kind')} not supported")


def slots_of(c, n):
    g = c["geometry"]
    if g.get("kind") in ("shapes", "cube"): return []   # no fixed slots: cells come from the placement table
    if g.get("kind") == "column": return [[g["start"][j] + i * g["dir"][j] for j in range(3)] for i in range(n)]
    if g.get("kind") == "cells": return [list(x) for x in g["cells"][:n]]
    raise ValueError(f"geometry {g.get('kind')} not supported")


def raw_space(c):
    """number of raw indices of a resolved run."""
    k = len(c.get("alphabet", [])); enc = c["geometry"].get("encoding"); n = n_slots(c)
    if enc == "shapes" and c["geometry"].get("kind") == "cube":
        import cube
        return cube.table_of(c).total
    if enc == "shapes":
        import shapes
        if not shapes.cached(c): raise ValueError("placement table not generated yet (components >= 2: python3 bruteforce/shapes.py --gen PROBLEM RUN, minutes to hours)")
        return shapes.table_of(c).total
    if enc == "varlen-base-k": return sum(k ** l for l in range(1, n + 1))
    if enc == "fixed-base-k": return k ** n
    raise ValueError(f"encoding {enc} not supported")


def filtered_space(c):
    """states left after `new` (must_extend: at least one new code) when the run depends on others; else raw_space. Before prunes."""
    k = len(c.get("alphabet", [])); m = len([a for a in c.get("new", []) if a in c.get("alphabet", [])]); n = n_slots(c); enc = c["geometry"].get("encoding")
    if not c.get("depends") or enc == "shapes": return raw_space(c)
    if enc == "varlen-base-k": return sum(k ** l - (k - m) ** l for l in range(1, n + 1))
    if enc == "fixed-base-k": return k ** n - (k - m) ** n
    raise ValueError(f"encoding {enc} not supported")


def cost_estimate(c, rows):
    """rough CPU time of a run: measured CPU ms per raw index (pruning included) of a results-db run with the same engine,
    preferring this run, then its dependencies, then the latest run. rows = breakdown() dicts by run. -> (cpu_hours, source run) or None."""
    pick = [c["id"]] + list(c.get("depends", [])) + sorted(rows, reverse=True)
    for r in pick:
        x = rows.get(r)
        if x and x["done"] > 1000 and x["cpu_h"] > 0: return raw_space(c) * x["cpu_h"] / x["done"], r   # done counts every raw index (skipped ones too)
    return None


def run_hash(c):
    """12 hex digits over the fields that change results (not notes, execution settings or the id): the run's identity for a results db."""
    d = {k: c.get(k) for k in SEMANTIC if k != "model" and (k not in ("world", "budget") or c.get(k))} | {"engine": c.get("model", {}).get("engine")}   # world/budget only when set: older hashes stay
    # canonical form: only what changes the results (stored hashes must not move when a file is re-saved or reordered)
    for k in ("prune", "depends", "new"):   # sets (the alphabet is NOT: its order is the digit order)
        if isinstance(d.get(k), list): d[k] = sorted(d[k], key=str)
    d["placement"] = d.get("placement") or "silent"
    if isinstance(d.get("constant"), list): d["constant"] = sorted(d["constant"], key=lambda b: json.dumps(b, sort_keys=True))
    if isinstance(d.get("blocks"), dict) and isinstance(d.get("alphabet"), list): d["blocks"] = {a: d["blocks"].get(a) for a in d["alphabet"]}   # unused codes of the set do not matter
    w = d.get("win")
    if isinstance(w, dict):   # fields of other win kinds and storage settings do not matter
        d["win"] = {k: v for k, v in w.items() if k in ("kind", "tmax") or (k == "min_gt" and w.get("kind") == "dead") or (k == "hook" and w.get("kind") == "custom")}
    return hashlib.sha256(json.dumps(d, sort_keys=True).encode()).hexdigest()[:12]


def auto_new(prob, run):
    """must_extend: the codes of `run` whose block state is in none of its dependencies' alphabets (compared by block state, sets may differ)."""
    c = prob.runs[run]; seen = {prob.runs[d]["blocks"][a] for d in c.get("depends", []) for a in prob.runs[d]["alphabet"]}
    return [a for a in c["alphabet"] if c["blocks"][a] not in seen]


def trigger_line(cfg):
    """umtest trigger.txt line of the run's trigger, in world coords (origin + at). Trigger None (a shapes state without piston) -> ""."""
    t = cfg["trigger"]
    if t is None: return ""
    if t.get("at") in PER_STATE: raise ValueError(f"trigger at = {t['at']}: chosen per state (use Problem.state_cfg(run, idx))")
    o = cfg["origin"]; x, y, z = (o[j] + t["at"][j] for j in range(3))
    k = t.get("kind")
    if k == "pulse":
        if t.get("block", "redstone_block") != "redstone_block" or t.get("removed_after_tick", 1) != 1: raise ValueError("umtest `pulse` = redstone_block for exactly 1 gt")
        return f"pulse {x} {y} {z}"
    if k in ("fire", "update"): return f"{k} {x} {y} {z}"
    if k == "poke": return decode.parse_trigger([x, y, z, t["block"]])
    raise ValueError(f"trigger kind {k} not supported")


def scenario_trigger(cfg):
    """test-case scenario.json trigger (coords relative to the case origin)."""
    t = cfg["trigger"]
    if t is None: raise ValueError("this state has no trigger (no piston)")
    x, y, z = t["at"]; k = t.get("kind")
    trigger_line(cfg)   # same restrictions
    return {"x": x, "y": y, "z": z, "block": t["block"]} if k == "poke" else {"x": x, "y": y, "z": z, "kind": k}


# ---------------------------------------------------------------- simulator engines (registry = the hooks)
UMBRUTE_SERIES = {"A": ["observer[facing=down]", "observer[facing=up]", "note_block", "glass", "redstone_lamp", "sandstone"],
                  "B": ["observer[facing=down]", "observer[facing=up]", "piston[facing=up]", "air", "piston[facing=down]", "redstone_block", "note_block"]}   # = digitBS in BruteMain.lean
_H4, _D6 = ["north", "east", "south", "west"], ["north", "east", "south", "west", "up", "down"]
UMBRUTE_SERIES["C"] = (["sandstone", "glass", "redstone_block", "slime_block", "honey_block", "note_block", "redstone_lamp"]   # = seriesC in BruteMain.lean / SERC in drv_pinhole_x.c
                       + [f"cyan_glazed_terracotta[facing={f}]" for f in _H4] + [f"observer[facing={f}]" for f in _D6]
                       + [f"piston[facing={f}]" for f in _D6] + [f"sticky_piston[facing={f}]" for f in _D6]
                       + [f"iron_trapdoor[facing={f},half={h},open={o}]" for f in _H4 for h in ("bottom", "top") for o in ("false", "true")])
UMBRUTE_PRUNES = {"opt1", "opt2", "s1_requeue"}


def canon(st):
    n, p = parse_block(st); d = {k: v[0] for k, v in BLOCK_PROPS.get(n, {}).items()}; d.update(p)
    return n, tuple(sorted(d.items()))


def check_umbrute(c, series=("A", "B", "C")):
    """why `umbrute` (hardcoded pin-hole column) cannot run this resolved run; [] = it can. series: the alphabets (prefixes) the engine knows."""
    bad = []; g = c["geometry"]
    if g.get("kind") != "column" or list(g.get("start", [])) != [0, 2, 0] or list(g.get("dir", [])) != [0, 1, 0]: bad.append("geometry must be the column start [0,2,0] dir [0,1,0]")
    if g.get("encoding") not in ("varlen-base-k", "fixed-base-k"): bad.append("encoding must be varlen-base-k (or fixed-base-k: exactly lmax blocks, series C)")
    if [(b["at"], canon(b["block"])) for b in c.get("constant", [])] != [([0, 0, 0], canon("piston[facing=up]")), ([0, 1, 0], canon("sticky_piston[facing=down]"))]: bad.append("constant must be P0 piston up at [0,0,0], S1 sticky piston down at [0,1,0]")
    t = c.get("trigger", {})
    if t.get("kind") != "pulse" or list(t.get("at", [])) != [0, -1, 0] or t.get("block") != "redstone_block": bad.append("trigger must be a redstone_block pulse at [0,-1,0]")
    if c.get("origin", [0])[0] != 0 or c.get("origin", [0, 0, 0])[2] != 0: bad.append("origin x and z must be 0")
    sts = [canon(c["blocks"][a]) for a in c.get("alphabet", [])]
    ser = [k for k, v in UMBRUTE_SERIES.items() if k in series and [canon(x) for x in v[:len(sts)]] == sts]
    if not ser: bad.append("alphabet must be a prefix (same order) of series " + " or ".join(f"{k} {UMBRUTE_SERIES[k]}" for k in series))
    elif g.get("encoding") == "fixed-base-k" and ser != ["C"]: bad.append("fixed-base-k only for series C")
    if c.get("win", {}).get("kind") != "flying": bad.append("win must be flying")
    if set(c.get("prune", [])) - UMBRUTE_PRUNES: bad.append(f"prunes {sorted(set(c.get('prune', [])) - UMBRUTE_PRUNES)} not implemented")
    if set(c.get("record", [])) - {"gt", "period", "t0", "velocity", "zt", "runtime"}: bad.append("records " + str(sorted(set(c.get("record", [])) - {"gt", "period", "t0", "velocity", "zt", "runtime"})) + " not implemented")
    return bad


def check_plain(c):
    """features only the shapes driver implements (world box, budget, geometry shapes) -> reasons."""
    bad = []
    if c.get("world"): bad.append("world restriction not implemented by this engine (umshapes-c / umshapes-ent-c only)")
    if c.get("geometry", {}).get("kind") == "shapes": bad.append("geometry shapes: engines umshapes-c / umshapes-ent-c only")
    if c.get("geometry", {}).get("kind") == "cube": bad.append("geometry cube: engine umcube-c only")
    return bad


def check_umshapes(c, engine="umshapes-c", bdir=("ai", "flat", "c")):
    """why umshapes-c (ai/flat/c/umshapes + bfworker_shapes.py) cannot run this resolved run; [] = it can."""
    bad = []; g = c.get("geometry", {}); w = c.get("world") or {}
    if g.get("kind") != "shapes" or g.get("encoding") != "shapes": bad.append("geometry and encoding must be shapes")
    if not c.get("budget"): bad.append("needs a [budget]")
    if not w.get("size") or any(not 1 <= int(x) <= 16 for x in w.get("size", [])): bad.append("world.size must be 1..16 per axis (C box 30^3)")
    ok = {"slime_block", "honey_block", "redstone_block", "sandstone", "glass", "piston", "sticky_piston"}
    for a in c.get("budget", {}):
        n, p = parse_block(c["blocks"].get(a, "?"))
        if n not in ok: bad.append(f"block {n} ({a}) not supported (facing-free blocks and pistons)")
        elif n not in ("piston", "sticky_piston") and p: bad.append(f"block {a}: properties not supported")
    t = c.get("trigger", {})
    if t.get("kind") != "update" or t.get("at") != "piston": bad.append('trigger must be { kind = "update", at = "piston" } (update to one piston, chosen per state)')
    if c.get("win", {}).get("kind") != "flying": bad.append("win must be flying")
    if c.get("constant"): bad.append("constant blocks not supported")
    import prunes
    if set(c.get("prune", [])) - set(prunes.NATIVE[engine]): bad.append(f"prunes {sorted(set(c.get('prune', [])) - set(prunes.NATIVE[engine]))} not supported (native: {sorted(prunes.NATIVE[engine])})")
    fa = g.get("facings")
    if fa is not None and (not fa or any(f not in ("down", "up", "north", "south", "west", "east") for f in fa) or len(set(fa)) != len(fa)): bad.append(f"geometry.facings {fa}: distinct values of down/up/north/south/west/east")
    b = os.path.join(ROOT, *bdir, "umshapes")
    if not os.access(b, os.X_OK): bad.append(f"C engine {b} not built: run {os.path.join(*bdir, 'build.sh')}")
    return bad


def check_umcube(c, binary="umcube", lazy=False):
    """why umcube-c (ai/flat/c/umcube + bfworker_cube.py) or umcube-memo-c (binary umcube_memo, --variant memo) cannot run this resolved run; [] = it can."""
    bad = []; g = c.get("geometry", {}); w = c.get("world") or {}
    if g.get("kind") != "cube" or g.get("encoding") != "shapes": bad.append('geometry kind must be cube with encoding "shapes"')
    if not 1 <= int(g.get("size", 0)) <= 6 or not 1 <= int(g.get("count", 0)) <= 12: bad.append("geometry.size 1..6, geometry.count 1..12")
    if not w.get("size") or any(not int(g.get("size", 0)) <= int(x) <= 16 for x in w.get("size", [])): bad.append("world.size must be geometry.size..16 per axis (C box 30^3)")
    if len(c.get("alphabet", [])) > 63: bad.append("at most 63 codes")
    import cube as _cube
    try:
        if _cube.table_of(c).total >= 2 ** 63: bad.append("raw index space >= 2^63: the flat index (db / C uint64) overflows; this N needs a smarter index first (prepared only)")
    except Exception: pass
    import cube
    for a in c.get("alphabet", []):
        try: cube.pack(c["blocks"][a])
        except Exception: bad.append(f"block {c['blocks'].get(a)} ({a}) not supported by drv_cube.c")
        if c["blocks"].get(a, "").split("[")[0] in ("air", "note_block", "honey_block"): bad.append(f"code {a}: air / note_block / honey_block are not part of this problem")
    t = c.get("trigger", {}); fire = lazy and t.get("kind") == "fire"
    if fire:   # lazy search, observer-fire roots: the updated_powered rule (a powered piston = a redstone block) does not apply
        if t.get("at") != "observer": bad.append('trigger must be { kind = "fire", at = "observer" } (the observer that fires, chosen per state)')
    elif t.get("kind") != "update" or t.get("at") != "piston": bad.append('trigger must be { kind = "update", at = "piston" } (update to one piston, chosen per state)')
    if c.get("win", {}).get("kind") != "flying": bad.append("win must be flying")
    if c.get("constant"): bad.append("constant blocks not supported")
    import prunes
    want = set(prunes.NATIVE["umcube-c"]) - ({"updated_powered"} if fire else set())
    if set(c.get("prune", [])) != want: bad.append(f"prune must be exactly the native rules {sorted(want)} (drv_cube.c applies all of them)")
    b = os.path.join(ROOT, "ai", "flat", "c", binary)
    if not os.access(b, os.X_OK): bad.append(f"C engine {b} not built: run ai/flat/c/build.sh")
    return bad


def check_umpinhole(binary="umpinhole"):
    """the C engine binary must be built (ai/flat/c/build.sh)."""
    b = os.path.join(ROOT, "ai", "flat", "c", binary)
    return [] if os.access(b, os.X_OK) else [f"C engine {b} not built: run ai/flat/c/build.sh"]


PROTOCOL = "um-bf-worker/1"   # JSON lines over stdin/stdout, see WORKER_PROTOCOL.md
HERE = os.path.dirname(os.path.abspath(__file__))


def check_protocol(c, needs_command=False, needs_umtest=False):
    """what the generic driver (bfdriver.py) + a protocol worker cannot do with this run; [] = can."""
    import prunes
    bad = check_plain(c); g = c.get("geometry", {})
    if g.get("kind") not in GEOMETRIES: bad.append(f"geometry {g.get('kind')} unknown")
    if g.get("encoding") not in ENCODINGS: bad.append(f"encoding {g.get('encoding')} unknown")
    bad += [f"prune {p}: {why}" for p, why in prunes.usable(c)]
    if needs_command and not c.get("model", {}).get("command"): bad.append("model.command (the worker's argv) is empty")
    if needs_umtest:
        try: trigger_line(c)
        except Exception as e: bad.append(f"trigger: {e}")
    if c.get("win", {}).get("kind") == "custom":
        try: load_hook(c["win"].get("hook", ""))
        except Exception as e: bad.append(f"win hook: {e}")
    return bad


ENGINES = {   # name -> status, text, check(resolved run) -> reasons it cannot run it ([] = can), command (argv prefix; the driver appends --config FILE)
    "umbrute": {"status": "implemented", "text": "Lean batch worker ai/lean/UM/BruteMain.lean, pin-hole column only, driven by pinhole/pinhole.py (not the generic driver)",
                "check": lambda c: check_umbrute(c) + check_plain(c), "driver": "pinhole"},
    "umflat-c": {"status": "implemented", "text": "C engine ai/flat/c/umpinhole (engine = locked umflat.c, byte-identical; ~50x umbrute) + umbrute re-runs of every notable result "
                 "(flying, dead >= 240 gt, undecided, out of scope, C overflow) and of --check-frac (default 1e-4) of the rest; stored values are umbrute's. "
                 "Same pin-hole column only, driven by pinhole/pinhole.py --engine umflat-c. Limitations: ai/flat/README.md",
                 "check": lambda c: check_umbrute(c, ("A", "B")) + check_plain(c) + check_umpinhole(), "driver": "pinhole"},
    "umflat-cx": {"status": "implemented", "text": "copy of umflat-c with series C: C engine ai/flat/c/umpinhole_x (drv_pinhole_x.c = drv_pinhole.c + the 45 blocks of the engine in every orientation, no air, "
                  "+ `fixlen` = exactly n blocks; engine byte-identical, series A/B bytes identical to umpinhole) + umbrute re-runs (BruteMain.lean seriesC, same re-check rules as umflat-c). "
                  "Series A, B and C towers of the pin-hole column, driven by pinhole/pinhole.py --engine umflat-cx",
                  "check": lambda c: check_umbrute(c) + check_plain(c) + check_umpinhole("umpinhole_x"), "driver": "pinhole"},
    "umshapes-c": {"status": "implemented", "text": "locked C engine (ai/flat/c/engine) + shapes driver drv_shapes.c (~1 us per attempt) for geometry shapes; "
                   "umtest (Lean) re-runs every notable result (flying, dead >= 240 gt, undecided, out of scope, C overflow) and --check-frac of the rest; "
                   "stored values are Lean's (out_of_world is C-only: Lean has no world box). Driven by bfdriver.py (range mode, worker bfworker_shapes.py)",
                   "check": check_umshapes, "command": [sys.executable, os.path.join(HERE, "bfworker_shapes.py")], "driver": "bfdriver", "ranges": True},
    "umcube-c": {"status": "implemented", "text": "locked C engine (ai/flat/c/engine) + cube driver drv_cube.c: N blocks in any cells of a size^3 cube, native prunes, one update to a piston; "
                 "umtest (Lean) re-runs every notable result and --check-frac of the rest (as umshapes-c). Driven by bfdriver.py (range mode, worker bfworker_cube.py)",
                 "check": check_umcube, "command": [sys.executable, os.path.join(HERE, "bfworker_cube.py")], "driver": "bfdriver", "ranges": True},
    "umcube-memo-c": {"status": "implemented", "text": "umcube-c with the engine COPY ai/flat/c/engine_memo (records which start cells a simulation accesses) + drv_cube_memo.c: exact per-placement memo, "
                      "a finished dead simulation answers every later state of the same placement and updated piston that agrees on the accessed blocks (byte-identical output, ~1.5-2x faster). "
                      "Same prunes, Lean re-checks and driver as umcube-c (worker bfworker_cube.py --variant memo)",
                      "check": lambda c: check_umcube(c, "umcube_memo"), "command": [sys.executable, os.path.join(HERE, "bfworker_cube.py"), "--variant", "memo"], "driver": "bfdriver", "ranges": True},
    "umcube-lazy": {"status": "implemented", "text": "trace-guided (lazy) search ai/flat/c/umcube_lazy (drv_cube_memo.c -DLAZYSEARCH) driven by lazyrun.py: runs the engine on a PARTIAL state, the first read of an undecided cell decides it; "
                    "exact, same prunes as the index search evaluated early (N=6 in ~14 min on 12 threads, the index search needs days). Roots: a piston that gets one block update (update / piston) or, without the "
                    "updated_powered rule, an observer that FIRES (fire / observer: no redstone block needed). Stores flying machines (one per mirror orbit) in the run's results db at the end (stop = nothing stored). "
                    "Launched through the problem's [launcher] (BF manage, script driver)",
                    "check": lambda c: check_umcube(c, "umcube_lazy", lazy=True), "driver": "pinhole"},
    "umshapes-ent-c": {"status": "prototype", "text": "ai/engines/MC26.3/Core_entities (untrusted model with entities: falling blocks, minecarts) + its drv_shapes.c, "
                       "same protocol and Lean re-checks as umshapes-c; for the old block set its bytes must equal umshapes-c's (speed / robustness test)",
                       "check": lambda c: check_umshapes(c, "umshapes-ent-c", ("ai", "engines", "MC26.3", "Core_entities", "c")),
                       "command": [sys.executable, os.path.join(HERE, "bfworker_shapes.py"), "--model", "MC26.3/Core_entities"], "driver": "bfdriver", "ranges": True},
    "lean-generic": {"status": "prototype", "text": "real Lean simulation through the protocol: bfworker_umtest.py runs umtest once per state (slow, ~0.1-1 s per state). "
                     "A fast generic Lean worker can replace it with the same protocol", "check": lambda c: check_protocol(c, needs_umtest=True),
                     "command": [sys.executable, os.path.join(HERE, "bfworker_umtest.py")], "driver": "bfdriver"},
    "mock": {"status": "prototype", "fake": True, "text": "fake deterministic outcomes (bfworker_mock.py): tests the formats, calls, database and tabs without simulating",
             "check": lambda c: check_protocol(c), "command": [sys.executable, os.path.join(HERE, "bfworker_mock.py")], "driver": "bfdriver"},
    "external": {"status": "protocol", "text": "any program speaking the worker protocol (e.g. a C++ simulator): set model.command to its argv",
                 "check": lambda c: check_protocol(c, needs_command=True), "driver": "bfdriver"},
    "gpu": {"status": "planned", "text": "GPU port of the simulator; same protocol (model.command) once it exists",
            "check": lambda c: check_protocol(c, needs_command=True) + ["GPU port: no worker yet (set model.command when one exists)"] * (not c.get("model", {}).get("command")), "driver": "bfdriver"},
}


def engine_command(c):
    """argv of the run's protocol worker (without --config)."""
    m = c.get("model", {}); e = ENGINES.get(m.get("engine"), {})
    cmd = m.get("command") or e.get("command")
    if not cmd: raise ValueError(f"engine {m.get('engine')}: no worker command")
    import shlex
    return shlex.split(cmd) if isinstance(cmd, str) else list(cmd)   # shell-like quoting: paths / arguments with spaces


def load_hook(spec):
    """'hooks.module:function' (module under bruteforce/, normally bruteforce/hooks/) -> function(record) -> bool."""
    import importlib
    if HERE not in sys.path: sys.path.insert(0, HERE)
    if ":" not in spec: raise ValueError("hook must be module:function")
    mod, fn = spec.split(":", 1); m = importlib.import_module(mod); f = getattr(m, fn)
    if not callable(f): raise ValueError(f"{spec} is not callable")
    return f


def driver_launcher(prob):
    """built-in [launcher] of the generic driver (bfdriver.py) for any problem: same console format as pinhole.py."""
    O = lambda flag, typ, default, help, **k: dict(flag=flag, type=typ, default=default, help=help, **k)
    return {"script": os.path.join(HERE, "bfdriver.py"), "args": ["--problem", prob.path], "db_flag": "--db", "status": ["--status"],
            "progress": r'\[[#-]+\]\s+(?P<pct>[\d.]+)%\s+(?P<text>.*)', "prompt": r'\? \[y', "default_mem_gb": 6, "default_nice": 10, "driver": "bfdriver",
            "option": [O("--start-run", "int", 0, "run to start from (0 = first incomplete)", min=0, max=10 ** 6, omit=0),
                       O("--only", "bool", False, "run only --start-run"),
                       O("--workers", "int", "cpus", "parallel worker processes (default: all hardware threads)", min=1, max=512),
                       O("--chunk-sec", "float", 0.5, "target seconds per batch", min=0.01, max=600),
                       O("--est-sec", "float", 3.0, "seconds of measurement for the estimate of the next run", min=0, max=600),
                       O("--check-frac", "text", "1e-6", "range-mode engines (umshapes-c): fraction of the non-notable states re-run on Lean umtest (notable ones always are)"),
                       O("-y", "bool", False, "start the next runs without asking")]}


def run_driver(prob, run):
    """'pinhole' or 'bfdriver': which program runs this run (its engine's driver)."""
    return ENGINES.get(prob.runs[run].get("model", {}).get("engine"), {}).get("driver", "bfdriver")


def worker_config(prob, run):
    """the JSON a protocol worker receives (--config FILE): everything needed to build and judge a state, nothing to resolve."""
    c = prob.runs[run]; n = n_slots(c)
    try: tl = trigger_line(c) if c["trigger"].get("at") not in PER_STATE else None
    except Exception: tl = None
    return {"protocol": PROTOCOL, "problem": prob.name, "run": run, "run_hash": run_hash(c), "alphabet": c["alphabet"], "blocks": c["blocks"],
            "slots": slots_of(c, n), "constant": c.get("constant", []), "origin": c["origin"], "placement": c.get("placement", "silent"),
            "trigger": c["trigger"], "trigger_line": tl, "win": c["win"], "tmax": int(c["win"].get("tmax", 400)), "records": c.get("record", []),
            "codes": prob.codes, "model": c.get("model", {}), "geometry": c["geometry"], "budget": c.get("budget", {}), "world": c.get("world") or {}, "prune": c.get("prune", [])}


def validate(raw, base_dir="."):
    """editor checks -> [(level 'error'|'warning'|'info', where, message)]. Never raises."""
    out = []; E = lambda w, m: out.append(("error", w, m)); W = lambda w, m: out.append(("warning", w, m)); I = lambda w, m: out.append(("info", w, m))
    try:
        if not raw.get("problem", {}).get("name"): E("problem", "name missing")
        for name, al in raw.get("alphabets", {}).items():
            if not al: W(f"alphabets.{name}", "empty")
            for code, st in al.items():
                if not re.fullmatch(r"[A-Za-z0-9_]+", code): E(f"alphabets.{name}.{code}", "code must be letters/digits/_")
                why = block_ok(st)
                if why: E(f"alphabets.{name}.{code}", why)
        for k, pr in raw.get("prunes", {}).items():
            if pr.get("status") not in ("P", "H"): W(f"prunes.{k}", "status should be P (proved) or H (hypothesis)")
        runs = raw.get("run", []); ids = [r.get("id") for r in runs]
        if len(set(ids)) != len(ids): E("runs", f"duplicate run ids {ids}")
        try: prob = Problem(os.path.join(base_dir, "problem.toml"), raw)
        except Exception as e: E("runs", f"cannot resolve: {e}"); return out
        order = {r: i for i, r in enumerate(ids)}
        for r, c in prob.runs.items():
            w = f"run {r}"
            for d in c.get("depends", []):
                if order.get(d, -1) > order[r]: W(w, f"depends on run {d}, which comes later in the list")
            if c.get("depends") and not c.get("new"): E(w, "depends on runs but `new` is empty: every state would repeat a dependency")
            if set(c.get("new", [])) - set(c.get("alphabet", [])): E(w, f"new {sorted(set(c['new']) - set(c['alphabet']))} not in the alphabet")
            if c.get("depends"):
                a = auto_new(prob, r)
                if sorted(a) != sorted(c.get("new", [])): W(w, f"new = {c.get('new')} but the blocks absent from the dependencies are {a}")
            for b in c.get("constant", []):
                why = block_ok(b.get("block", "?"))
                if why: E(w, f"constant {b.get('at')}: {why}")
            g = c.get("geometry", {})
            if g.get("kind") not in GEOMETRIES: E(w, f"geometry kind {g.get('kind')} unknown")
            if g.get("encoding") not in ENCODINGS: E(w, f"encoding {g.get('encoding')} unknown")
            if g.get("kind") in ("shapes", "cube"):
                W(w, "ASSUMPTION (flagged): pistons start retracted, static start, one update to one piston: machines needing another start are not searched")
                if int(g.get("components", 1)) > 1: W(w, "components >= 2: halted (needs pruning first, see shapes.py); placement tables are huge")
                try: I(w, f"raw space {raw_space(c):,} indices, budget {c.get('budget')}, run hash {run_hash(c)}")
                except Exception as e: W(w, f"geometry: {e}")
            else:
              try:
                n = n_slots(c); sl = slots_of(c, n); cst = {tuple(b["at"]) for b in c.get("constant", [])}
                if cst & {tuple(x) for x in sl}: E(w, f"slots overlap the constant blocks at {sorted(cst & {tuple(x) for x in sl})}")
                if g.get("encoding") == "fixed-base-k" and "air" not in [parse_block(c["blocks"][a])[0] for a in c["alphabet"]]: W(w, "fixed-base-k without air in the alphabet: every slot is filled")
                I(w, f"raw space {raw_space(c):,} indices, {n} slots, run hash {run_hash(c)}")
              except Exception as e: E(w, f"geometry: {e}")
            t = c.get("trigger", {})
            if t.get("kind") not in TRIGGERS: E(w, f"trigger kind {t.get('kind')} unknown")
            elif t.get("at") in PER_STATE:
                if g.get("kind") not in ("shapes", "cube"): E(w, f'trigger at = "{t["at"]}" needs geometry shapes or cube')
            else:
                try: trigger_line(c)
                except Exception as e: E(w, f"trigger: {e}")
            if c.get("win", {}).get("kind") not in WINS: E(w, f"win kind {c.get('win', {}).get('kind')} unknown")
            if c.get("win", {}).get("kind") == "custom":
                try: load_hook(c["win"].get("hook", ""))
                except Exception as e: E(w, f"custom win hook {c['win'].get('hook')!r}: {e}")
            if c.get("win", {}).get("kind") in ("dead", "custom") and ENGINES.get(c.get("model", {}).get("engine"), {}).get("driver") == "pinhole":
                W(w, f"win {c['win']['kind']}: only the generic driver (protocol engines) applies it; umbrute searches flying machines")
            if set(c.get("record", [])) - set(RECORDS): E(w, f"unknown records {sorted(set(c['record']) - set(RECORDS))}")
            hp = [p for p in c.get("prune", []) if raw.get("prunes", {}).get(p, {}).get("status") == "H"]
            if hp: I(w, f"prunes {hp} are hypotheses [H]: results hold only under them")
            for o in raw.get("launcher", {}).get("option", []):
                if o.get("from"):
                    v = c
                    try:
                        for k in o["from"].split("."): v = v[int(k)] if isinstance(v, list) else v[k]
                    except (KeyError, IndexError, ValueError, TypeError): W(w, f"launcher option {o.get('flag')}: run field {o['from']} not found")
            eng = c.get("model", {}).get("engine")
            if eng not in ENGINES: E(w, f"engine {eng} unknown (known: {list(ENGINES)})")
            else:
                why = ENGINES[eng]["check"](c)
                (W if ENGINES[eng]["status"] == "planned" else E)(w, f"engine {eng} cannot run it: " + "; ".join(why)) if why else I(w, f"engine {eng} can run it")
    except Exception as e: E("config", f"{type(e).__name__}: {e}")
    return out


# ---------------------------------------------------------------- TOML writer (tomllib only reads)
def _key(k): return k if re.fullmatch(r"[A-Za-z0-9_-]+", k) else json.dumps(k)


def _val(v):
    if isinstance(v, bool): return "true" if v else "false"
    if isinstance(v, (int, float)): return repr(v)
    if isinstance(v, str): return json.dumps(v, ensure_ascii=False)   # TOML basic strings accept JSON escapes
    if isinstance(v, list): return "[" + ", ".join(_val(x) for x in v) + "]"
    if isinstance(v, dict): return "{ " + ", ".join(f"{_key(k)} = {_val(x)}" for k, x in v.items()) + " }" if v else "{}"
    raise TypeError(f"cannot write {type(v)}")


def _inline(v):   # small tables / lists of small tables stay on one line (or one element per line)
    return isinstance(v, dict) and all(not isinstance(x, (dict, list)) or (isinstance(x, list) and all(not isinstance(y, dict) for y in x)) for x in v.values()) and len(_val(v)) < 120


def dumps(raw, header=""):
    """TOML text of a config dict (tables, [[run]] / [[launcher.option]] arrays, small tables inline, lists of tables one per line)."""
    out = [header.rstrip() + "\n"] if header else []
    def tlist(k, v): return f"{_key(k)} = [\n" + "".join(f"  {_val(x)},\n" for x in v) + "]"
    def is_tlist(v): return isinstance(v, list) and v and all(isinstance(x, dict) for x in v)
    def table(path, d):
        lines, subs, arrs = [], [], []
        for k, v in d.items():
            if isinstance(v, dict) and not (path and _inline(v)): subs.append((k, v))
            elif is_tlist(v) and k in ("run", "option"): arrs.append((k, v))
            elif is_tlist(v): lines.append(tlist(k, v))
            else: lines.append(f"{_key(k)} = {_val(v)}")
        if path and (lines or (not subs and not arrs)): out.append(f"\n[{path}]")
        out.extend(lines)
        for k, v in subs: table(f"{path}.{_key(k)}" if path else _key(k), v)
        for k, v in arrs:
            name = f"{path}.{_key(k)}" if path else _key(k)
            for x in v:
                out.append(f"\n[[{name}]]")
                sub = {kk: vv for kk, vv in x.items() if isinstance(vv, dict) and not _inline(vv)}
                out.extend(tlist(kk, vv) if is_tlist(vv) else f"{_key(kk)} = {_val(vv)}" for kk, vv in x.items() if kk not in sub)
                for kk, vv in sub.items(): table(f"{name}.{_key(kk)}", vv)   # TOML: sub-table of the last array element
    table("", raw)
    return "\n".join(out).lstrip("\n") + "\n"


def save(path, raw, header=""):
    """write atomically; the previous file is kept as problem.toml.bak. Refuses text that does not read back identically."""
    txt = dumps(raw, header)
    if tomllib.loads(txt) != raw: raise ValueError("TOML writer round-trip mismatch (not saved)")
    os.makedirs(os.path.dirname(os.path.abspath(path)), exist_ok=True)
    if os.path.exists(path): shutil.copy2(path, path + ".bak")
    tmp = path + ".tmp"
    with open(tmp, "w") as f: f.write(txt)
    os.replace(tmp, path)


def world(cfg, blocks):
    """(blocks in world coords, umtest trigger line) for a replay; blocks relative to cfg's origin."""
    o = cfg["origin"]
    return [(x + o[0], y + o[1], z + o[2], n, pr) for x, y, z, n, pr in blocks], trigger_line(cfg)


def max_ticks(code, gt, info, tmax, codes):
    """ticks to replay a candidate: dead -> gt+1, flying -> 2 periods after its start (>= 100), undecided -> tmax, loop/oos -> 100."""
    if code == codes.get("flying"):
        kv = dict(x.split("=", 1) for x in (info or "").split() if "=" in x)
        return max(100, int(kv.get("t0", 0)) + 2 * int(kv.get("p", 0)) + 2)
    if code == codes.get("undecided"): return tmax
    if code in (codes.get("loop_in_place"), codes.get("out_of_scope")): return 100
    return gt + 1


def outcome(code, codes):
    if code < codes.get("dead_long", 240): return "dead"
    return next((k for k, v in codes.items() if v == code), str(code))


def connect(path):
    """read-only (a search may still be writing)."""
    con = sqlite3.connect(f"file:{path}?mode=ro", uri=True, timeout=30); con.execute("PRAGMA query_only=1"); return con


_DBC, _DBC_LOCK, _DBC_KEYS = {}, None, {}


def db_cached(path, name, fn):
    """fn(read-only connection) memoized per (db, name) while the db files (db, -wal) keep their size and mtime.
    Thread-safe: the GUI preloads in background threads (gui.py); a caller asking for a key being computed waits for it."""
    global _DBC_LOCK
    import threading
    if _DBC_LOCK is None: _DBC_LOCK = threading.Lock()
    st = tuple((os.stat(p).st_mtime_ns, os.stat(p).st_size) if os.path.exists(p) else None for p in (path, path + "-wal"))
    key = (os.path.abspath(path), name)
    with _DBC_LOCK: lk = _DBC_KEYS.setdefault(key, threading.Lock())
    with lk:
        hit = _DBC.get(key)
        if hit and hit[0] == st: return hit[1]
        con = connect(path)
        try: v = fn(con)
        finally: con.close()
        _DBC[key] = (st, v)
        return v


def breakdown_of(path, codes):
    """breakdown() of the db at `path`, cached (db_cached)."""
    return db_cached(path, ("breakdown", codes.get("flying"), codes.get("win", 254)), lambda con: breakdown(con, codes))   # the only codes it reads


def db_runs(con):
    return {r: (json.loads(p), tot, done) for r, p, tot, done in con.execute("SELECT run, params, raw_total, done_raw FROM runs")}


def db_info(path):
    """size of the db and its WAL/SHM files, last change, free disk space of its folder."""
    fs = [path + x for x in ("", "-wal", "-shm") if os.path.exists(path + x)]
    d = os.path.dirname(os.path.abspath(path))
    while not os.path.isdir(d): d = os.path.dirname(d)   # the db (and its folder) may not exist yet
    free = shutil.disk_usage(d).free
    return {"exists": os.path.exists(path), "bytes": sum(os.path.getsize(f) for f in fs), "files": fs,
            "mtime": max((os.path.getmtime(f) for f in fs), default=None), "free": free}


def stored_trace(con, run, idx):
    """trace stored by the generic driver (record 'trace') or None."""
    try: r = con.execute("SELECT data FROM traces WHERE run=? AND idx=?", (run, idx)).fetchone()
    except sqlite3.OperationalError: return None   # db without table traces (pinhole.py)
    return json.loads(zlib.decompress(r[0])) if r else None


def breakdown(con, codes):
    """per run: progress, simulated / pruned, flying count, CPU and wall time, stored bytes."""
    by = {r: (n, b) for r, n, b in con.execute("SELECT run, COUNT(*), SUM(LENGTH(data)) FROM chunks GROUP BY run")}
    fl = dict(con.execute("SELECT run, COUNT(*) FROM special WHERE code=? GROUP BY run", (codes.get("flying"),)).fetchall())
    sp = dict(con.execute("SELECT run, COUNT(*) FROM special GROUP BY run").fetchall())
    wn = dict(con.execute("SELECT run, COUNT(*) FROM special WHERE code=? GROUP BY run", (codes.get("win", 254),)).fetchall())
    out = []
    for r, tot, done, sim, busy, wall, par in con.execute("SELECT run, raw_total, done_raw, sim, busy_ms, wall, params FROM runs ORDER BY run"):
        try: par = json.loads(par or "{}")
        except ValueError: par = {}
        n, b = by.get(r, (0, 0))
        out.append({"run": r, "total": tot, "done": done, "pct": 100 * done / tot if tot else 0, "sim": sim, "pruned": done - sim, "flying": fl.get(r, 0), "win": wn.get(r, 0),
                    "special": sp.get(r, 0), "cpu_h": (busy or 0) / 3.6e6, "wall_h": (wall or 0) / 3600, "att_s": sim / (busy / 1000) if busy else None,
                    "chunks": n, "bytes": b or 0, "run_hash": par.get("run_hash"), "engine": par.get("engine"), "worker": " ".join(str(par[k]) for k in ("worker", "worker_version") if par.get(k))})
    return out


def select(con, prob, runs, notable, n_random, seed=0, progress=lambda m: None):
    """candidates of `runs`: every row of table `special` whose code is in `notable` (outcome names of [results].codes),
    plus n_random uniformly random simulated, non-flying, not already chosen indices per run (rejection sampling over the chunk bytes).
    -> list of dict(run, idx, code, gt, info, pick)"""
    C = prob.codes; want = [C[n] for n in notable if n in C]; rng = random.Random(seed); out = []
    for r in runs:
        got = set()
        if want:
            for idx, code, gt, info in con.execute("SELECT idx, code, gt, info FROM special WHERE run=? AND code IN (%s) ORDER BY idx" % ",".join(map(str, want)), (r,)):
                out.append({"run": r, "idx": idx, "code": code, "gt": gt, "info": info or "", "pick": "notable"}); got.add(idx)
        if n_random <= 0: continue
        ch = con.execute("SELECT lo, hi FROM chunks WHERE run=?", (r,)).fetchall()
        tot = sum(hi - lo for lo, hi in ch)
        if not tot: continue
        cum, c = [], 0
        for lo, hi in ch: c += hi - lo; cum.append(c)
        cache, found, tries = {}, 0, 0
        bad = {C.get("pruned", 255), C.get("flying", 250)}
        while found < n_random and tries < 20000:   # a uniformly random chunk, then a uniformly random simulated (stored) index of it: the pruned bytes are not stored
            tries += 1; lo, hi = ch[rng.randrange(len(ch))]
            if lo not in cache:
                if len(cache) > 64: cache.clear()
                cache[lo] = chunkz.sparse(con.execute("SELECT data FROM chunks WHERE run=? AND lo=?", (r, lo)).fetchone()[0])
            _, offs, vals = cache[lo]
            if not len(offs): continue
            k = rng.randrange(len(offs)); b = int(vals[k]); idx = lo + int(offs[k])
            if b in bad or idx in got: continue
            row = con.execute("SELECT code, gt, info FROM special WHERE run=? AND idx=?", (r, idx)).fetchone()
            code, gt, info = row if row else (b, b if b < C.get("dead_long", 240) else -1, "")
            out.append({"run": r, "idx": idx, "code": code, "gt": gt, "info": info or "", "pick": "random"}); got.add(idx); found += 1
        progress(f"run {r}: {found} random")
    return out


def build(prob, cands):
    """attach the fully built state, tower name, outcome and replay length to each candidate (in place)."""
    for c in cands:
        cfg = prob.runs[c["run"]]
        c["tower"] = ".".join(prob.decode(c["run"], c["idx"])); c["outcome"] = outcome(c["code"], prob.codes)
        c["max_ticks"] = max_ticks(c["code"], c["gt"], c["info"], cfg["win"]["tmax"], prob.codes)
        c["blocks"] = prob.state(c["run"], c["idx"])
        if cfg["geometry"].get("encoding") == "shapes": c["trigger"] = prob.trigger_at(c["run"], c["idx"])   # per-state trigger (extract files)
    return cands


def bstr(b):
    x, y, z, n, p = b
    return f"{x},{y},{z} {n}" + ("[" + ",".join(f"{k}={v}" for k, v in p.items()) + "]" if p else "")


def unbstr(s):
    pos, st = s.split(" ", 1); return (*map(int, pos.split(",")), *parse_block(st))


RUN_KEYS = ("origin", "model", "placement", "constant", "trigger", "win", "geometry", "alphabet_set", "alphabet", "blocks", "new", "depends", "lmax", "prune", "prune_note")


def write_extract(path, prob, cands, db_params, note=""):
    """JSON, one candidate per line (diff-friendly). Each candidate carries its full state, so the file stands alone."""
    runs = sorted({c["run"] for c in cands})
    head = {"format": EXTRACT_FORMAT, "created": time.strftime("%Y-%m-%d %H:%M:%S"), "note": note,
            "problem": {"name": prob.name, "title": prob.info.get("title", ""), "file": os.path.relpath(prob.path, ROOT)},
            "codes": prob.codes,
            "prunes": {p: prob.raw["prunes"][p] for p in sorted({p for r in runs for p in prob.runs[r].get("prune", [])})},
            "runs": {str(r): dict({k: prob.runs[r][k] for k in RUN_KEYS if k in prob.runs[r]}, db_params=db_params.get(r)) for r in runs}}
    os.makedirs(os.path.dirname(os.path.abspath(path)), exist_ok=True)
    with open(path, "w") as f:
        body = json.dumps(head, indent=1)[:-2]
        f.write(body + ',\n "candidates": [\n')
        for i, c in enumerate(cands):
            d = {k: c[k] for k in ("run", "idx", "tower", "outcome", "code", "gt", "info", "pick", "max_ticks")}
            d["state"] = [bstr(b) for b in c["blocks"]]
            f.write("  " + json.dumps(d) + (",\n" if i < len(cands) - 1 else "\n"))
        f.write(" ]\n}\n")
    return os.path.getsize(path)


def read_extract(path):
    """-> (header dict, candidates with 'blocks' rebuilt)"""
    with open(path) as f: d = json.load(f)
    if d.get("format") != EXTRACT_FORMAT: raise ValueError(f"not an extract file ({d.get('format')})")
    cs = d.pop("candidates")
    for c in cs: c["blocks"] = [unbstr(x) for x in c["state"]]
    return d, cs
