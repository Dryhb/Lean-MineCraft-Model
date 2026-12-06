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


def usable(c):
    """[(prune, reason)] for the run's prunes the driver (or the run's native range worker) cannot apply."""
    nat = NATIVE.get(c.get("model", {}).get("engine"), {})
    return [(p, "unknown to the generic driver") if p not in PRUNES else (p, PRUNES[p][0](c)) for p in c.get("prune", [])
            if p not in nat and (p not in PRUNES or PRUNES[p][0](c))]
