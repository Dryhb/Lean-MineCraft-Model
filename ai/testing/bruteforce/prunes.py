"""Pruning rules of the generic driver (bfdriver.py), Python ports of BruteMain.lean `keep` (pin-hole column with P0 piston up 2 below slot 0).
Each rule: applies(cfg) -> reason it cannot be used ('' = usable), keep(cfg, states) -> False = skip the state.
`states` = block states of the slots, first slot first (parsed: (name, props)). All rules are [H] (unproved necessary conditions), like in Lean.
The driver also always skips (not a prune): states without a `new` code when the run depends on others, and (varlen) a trailing air."""
PUSH = 12   # piston push limit
SERIES_A = {"observer", "note_block", "glass", "redstone_lamp", "sandstone"}


def _air(b): return b[0] == "air"
def _pu(b): return b[0] in ("piston", "sticky_piston") and b[1].get("facing") == "up"
def _pd(b): return b[0] in ("piston", "sticky_piston") and b[1].get("facing") == "down"
def _ou(b): return b[0] == "observer" and b[1].get("facing") == "up"


def _column(c):
    g = c["geometry"]; cst = {tuple(b["at"]): b["block"].split("[")[0] for b in c.get("constant", [])}
    if g.get("kind") != "column" or list(g.get("dir", [])) != [0, 1, 0]: return "needs a vertical column geometry (dir 0,1,0)"
    s = g["start"]
    if cst.get((s[0], s[1] - 2, s[2])) != "piston": return "needs P0 (piston) 2 below slot 0"
    return ""


def opt1_keep(c, st):
    """every air gap needs a piston facing into it (up-piston just below, or down-piston just above)."""
    for i, b in enumerate(st):
        if _air(b) and not ((i >= 1 and _pu(st[i - 1])) or (i + 1 < len(st) and _pd(st[i + 1]))): return False
    return True


def opt2_keep(c, st):
    """P0 pushes S1 + the blocks up to the first air (<= 12); every block must be within 12 above an up-piston (P0 included) or 12 below a down-piston."""
    i0 = next((i for i, b in enumerate(st) if _air(b)), len(st))
    if 1 + i0 > PUSH: return False
    for i, b in enumerate(st):
        if _air(b): continue
        ok = i + 2 <= PUSH or any((j < i and _pu(st[j]) and i - j <= PUSH) or (j > i and _pd(st[j]) and j - i <= PUSH) for j in range(len(st)))
        if not ok: return False
    return True


def s1_keep(c, st):
    """series A (no pistons / air in the tower): P0 must be re-powered: slot 0 = observer up, or a conductor at slot 0 with an observer up at slot 1."""
    if any(b[0] not in SERIES_A for b in st): return True   # rule (as in Lean) only for towers of series A blocks: a redstone block or piston could power P0 otherwise
    cond = lambda b: b[0] in ("note_block", "redstone_lamp", "sandstone")
    return _ou(st[0]) or (cond(st[0]) and len(st) > 1 and _ou(st[1]))


PRUNES = {"opt1": (_column, opt1_keep), "opt2": (_column, opt2_keep), "s1_requeue": (_column, s1_keep)}
# prunes applied inside a native range worker (not by this driver): engine -> names. [H] like the others.
NATIVE = {"umshapes-c": {"mixed_facing": "drv_shapes.c: skip states whose pistons all face the same way (0 or 1 piston included)"}}
NATIVE["umcube-c"] = {"interaction_range": "drv_cube.c: every block has another block within Manhattan distance 4", "two_ns_pistons": "drv_cube.c: >= 2 pistons facing north or south",
                      "power_source": "drv_cube.c: >= 1 observer or redstone block", "piston_reach": "drv_cube.c: a piston within reach of a source (redstone block <= 2, observer <= 3 Manhattan)",
                      "translation": "drv_cube.c: placement bounding box touches the x=0, y=0, z=0 cube faces", "updated_powered": "drv_cube.c: the updated piston is powered at the start (engine pistonSignal)",
                      "ns_front": "drv_cube.c: the >= 2 N/S pistons each have a block directly in front", "pull_support": "drv_cube.c: with both a north and a south counted piston the state needs a sticky piston or slime block",
                      "source_useful": "drv_cube.c: every source within reach of a piston", "mirror": "drv_cube.c: one representative per east-west / north-south mirror orbit",
                      "tc_needs_support": "drv_cube.c: terracotta only with a slime block or sticky piston", "obs_needed": "drv_cube.c: trapdoor / lamp / glass only with an observer",
                      "slime_adjacent": "drv_cube.c: every slime block has a face-adjacent block", "plain_attached": "drv_cube.c: every plain block touches a piston, slime, observer or redstone block",
                      "trapdoor_observed": "drv_cube.c: every trapdoor is in the facing cell of an observer"}
NATIVE["umcube-lazy"] = NATIVE["umcube-c"]   # same rules, evaluated early by the lazy search
NATIVE["umcube-memo-c"] = NATIVE["umcube-c"]   # same drv_cube.c logic in drv_cube_memo.c + engine_memo (+ the exact access memo, which is not a prune)
NATIVE["umshapes-ent-c"] = NATIVE["umshapes-c"]   # same drv_shapes.c logic in ai/engines/MC26.3/Core_entities


def usable(c):
    """[(prune, reason)] for the run's prunes the driver (or the run's native range worker) cannot apply."""
    nat = NATIVE.get(c.get("model", {}).get("engine"), {})
    return [(p, "unknown to the generic driver") if p not in PRUNES else (p, PRUNES[p][0](c)) for p in c.get("prune", [])
            if p not in nat and (p not in PRUNES or PRUNES[p][0](c))]
