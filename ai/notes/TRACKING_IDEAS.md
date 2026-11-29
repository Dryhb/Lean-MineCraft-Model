# Useless-piston tracking (saved for later, 2026-11-28; NOT started)

Goal [H]: density bound with only "useful" pistons counted: |v|(C + 12·n_M) ≤ 4·n_M·T.

- Why not "pistons that act during the period" [H]: pistons may exchange roles over a period (A pushes, ends in a
  cargo position; cargo B ends in A's old position shifted). The density proof needs the counted set to return to
  itself shifted by v (potential equal at both ends [P] for type classes, each counted piston travels |v| [P']).
- Sound class [H]: σ(q) = (end cell of the piston starting at q) − v permutes the piston cells of s; M = smallest set
  containing every acting piston, closed under σ. Then M returns exactly to M + v. Pistons outside M never act in
  any period and never take an acting piston's place ("useless forever").
- Work: (1) identity transport per tick through moving-block records (needs "each block moves at most once per tick
  without 0-ticks" [H]); (2) class accounting for a marked set that moves with its blocks = re-proof of the class
  accounting chain P2KBase + P2KRet (~2000 lines) for markings instead of block types; (3) closure M + period
  assembly (~400 lines). Reusable as a generic marking framework (other piston types).
- Rejected: the glass swap (two runs in lockstep; note-block instruments; powered pistons queue extension events).

# One-row (1D) theorem: remaining hypotheses (saved for later, 2026-11-28)

Proved [P]: `oneRow_core` (rank argument), `oneRow_power`, `oneRow_ray`, `entry_resolve`/`entry_row`.
`oneRow_static` is [P] from the tracked `OneRowBridge`, whose open parts are [H]:
1. order invariant: the order of real blocks along the row never changes over a period, every block advances
   (engine-wide induction + period argument);
2. off-row invariant: at every push the off-row cells are air / heads / moving blocks (engine-wide induction);
3. pull-chain stickiness: blocks between a puller and a pulled block are slime/honey (resolver lemma, short:
   same induction as `oneRow_ray`, with the stickyChain link "cell i−1 sticky" for every added cell i ≥ 1);
4. side-most count #sticky ≥ (rows without a piston)/4 over a period (needs 1).

# Simulation 2026-11-28 (lean/archive/Sim2Row.lean, `lake env lean` + #eval)
Row z = 0: piston facing east at x = 0, sticky piston facing west at x = 2; power = redstone blocks placed/removed
in row z = 1 (external, not part of a machine). Cycle: Q powered → extends; unpowered → pulls P 0 → 1; P powered →
pushes Q 2 → 3; unpowered → retracts. Result: P at 1, Q at 3 (shift +1), no 0-tick, in scope.
So a single row CAN advance with side power: the "every row holds a piston" case does not force a non-piston in
that row; the open question is only whether the powering row can move along with it.
