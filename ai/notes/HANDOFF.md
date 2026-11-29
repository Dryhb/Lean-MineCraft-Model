# Handoff (2026-11-28)

## Proved today (all in lean/UM/Speed, `lake build` green, axioms propext/Classical.choice/Quot.sound)
- `speed_bound` (Final.lean): Myren 80/13 b/s on the full engine. PDF: SPEED_THEOREM.pdf.
- `densityBound3'` (DensK3J.lean): |v|(C+12n) ≤ 4nT, density bound 80d/(12d+1).
- `powerBoundNP` (Strict3J.lean): power bound when ≥1 non-piston block. Strict bound conditional (NonPistonK3', open).
- `slimeFreeBound` (SlimeFreeFinal.lean): slime-free axis machines |v|(13C+11r) ≤ 4CT, r = rows. PDF: SLIMEFREE_THEOREM.pdf.
- Iron trapdoor added to the model (BS.trapdoor); all proofs fixed.

## Next steps
1. R1 dichotomy: slime-free ⇒ slimeFreeBound, else ≥1 slime block (non-piston) ⇒ powerBoundNP. Also derive the per-tick
   SlimeFreeS/SlimeFreeBE hypotheses of ReachAx from the start state via InvSlimeA (QS, slime_ph1/2/3).
2. MODEL_FACTS.md: prove the known redstone facts to validate the model.
3. Open: lower bound on r/C (rows), cost of slime resets, ShadowPlan.lean lemmas (statements only).

## Rules / lessons
- ALWAYS build under the memory cap: `systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0 lake build ...`;
  one Lean process at a time; never pkill (pkill -f matches your own shell).
- No sorry, no axioms or new theorem hypotheses without the user's approval. No open-ended engine searches with Python:
  only quick targeted checks.
- Avoid generic `repeat' first | exact ...` tactics on engine bodies (they blew memory); write explicit pres_bind/pres_ite chains.
- The user prefers that I prove things myself. Agents cost context and usage: launch them only when the user approves.
- Tools: testing/geom (geometry framework, cross-checked against Lean), lean/.lake/build/bin/umsched (scheduled-trigger driver).
