# idea3b: stronger bound from geometry + power (push limit 12, no 0-tick) — condensed from the agent report
Units: s = blocks/tick (b/s = 20 s). Myren 4/13 = 0.30769 (6.1538). Code here: row*.py, pass*.c, lp.py, model_fixed.py, exact_small.py.

## Findings
1. Geometry alone gives NO uniform gain: infinite periodic row [piston, 12 blocks, air] (period 14, all +x) runs at exactly
   4/13 with all rules satisfied (row.py). Finite rows: 1/6 without a rear drag, 4/13 with one engine-faithful rear drag per
   window (rowopt2.py, rowlp.py up to n=208) => surface cost only. Shadow lemma / run law / slime density / power-free local LPs: gain 0.
2. Small machines: idea3's 0.1625 was a value-iteration readout artifact; exact best cycle = 1/6. Bug in research/idea3/model.py
   (slime branch lines traced sideways); model_fixed.py fixes it, same numbers.
3. NEW pass lemma (class: every block move is +x; any piston facing, pulls allowed). Facts: extended/retracting piston
   immovable from extension t to t'+2 (F1); retraction needs power loss through a power component in N0(p) (5 non-front faces
   + 5 QC faces of p+y), which moves or (observer) ends a pulse (then β ≥ 1) (F2); a non-piston moves ≤ once per 3 ticks,
   slack = 1-3s (F3). Lemma: acts cut by a moving non-piston X at one offset ≤ (1/3)·slack_X + O(C); ≤ 1·slack_X for the
   triple row (dy,dz)=(-1,0). Certified by an exact integer potential (max 4) over a moving window (pass_cert.c, 131k / 1M
   states; includes late retraction and QC-BUD); λ = 3/10 has a positive cycle, so 1/3 is tight in the relaxation.
   Offsets: L' = 6/3 + 1 + 1/3 = 10/3 (L' = 3 if all pistons face +x).
4. LP (lp.py): s* = 12L'/(39L'+1). L' = 10/3: s ≤ 40/131 = 0.305344 -> **6.1069 b/s**; all pistons +x: 6.1017 b/s.
   Observer pulse-end channel never helps. Valid for all sizes, but only in the +x-only class.

## Lean certificate shape
PushTrace + facing + `off : Act -> (Fin C × Nat)` (power-cutting non-piston, moves then, offset in N0) + "all moves +x" +
nonempty flag; pass lemma = periodic potential R_b + one finite table (cert_single.txt, cert_triple.txt; not yet inspected),
checkable by decide (≈131k states / 516k edges) or ~10 hand cases; final linear combination with multipliers (1, 1/L', 3+1/L').

## Risks / open
Not universal (sideways/backward/diagonal moves excluded; next: count non-+x moves as waste in the same LP). Bridge facts to
prove in the engine: N0 enumeration (back face can't be the cutter), observer-off => β ≥ 1, power lost in the move's tick,
QC-BUD only delays. Relaxation may be loose (true λ could be smaller). Boundary O(C) terms: routine K-period limit.
