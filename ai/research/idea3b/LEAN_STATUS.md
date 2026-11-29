# Layer B (UM/PassLemma.lean) status

## Proved in Lean (no sorry, axioms: propext/Classical.choice/Quot.sound only)
- `GeomTrace` (PistonTrace + stepX, pushMove, inj, retr/F1, disj, att/bnd, cutter/offs/cutT/F2). F3 (non-piston
  moves >= 3 apart) is not a field: it follows from `busy` + `move` + `pushMove`.
- `back_impossible`: the back face -x is never the cutter (X would move into the standing pusher; uses F1 + inj).
  So the 10 faces of N0 reduce to 9 offsets in 7 rows (`row_mem`): triple row (dy,dz)=(1,0) and 6 single rows.
- `per_cutter`, `pass_of_rows`: per-row lemmas => `nActs N + 9 snp N <= 3 (C-nP) N + bnd + 3 (C-nP) rowK C`.
- `toPassTrace`, `geom_bound`: => PassTrace => `59 |v| <= 18 T` (via `passBoundA`), CONDITIONAL on the two targets.
- `rowBoundSingle` (UM/RowSingle.lean): RowBoundSingle proved.
- `rowBoundTriple_of_single`, `rowBoundTriple` (UM/RowTriple.lean): RowBoundTriple proved FROM RowBoundSingle, no new
  potential. The triple row is the 3 offsets (dx,1,0), dx in {-1,0,1}, and cuts split over them. For each dx, the
  unimodular shear L(x,y,z) = (x - dx*y, y, y+z) fixes ex, is injective and maps (dx,1,0) to (0,1,1), a single-row
  (1,1) offset. `shearT T X dx` = T with positions mapped by L, only X's cuts at (dx,1,0) attributed, bnd := |acts|.
  It is a GeomTrace with the same acts and pushes. So 3 cuts_dx + 3 pushes <= N + rowK C; sum over dx.
  (Why the additive potential failed: the split is per OFFSET, not per piston. Each offset gets slack/3.)
- `geom_bound_final` (UM/GeomFinal.lean): `59 |v| <= 18 T` for +x geometric traces, UNCONDITIONAL.

## Targets (both now proved, see above)
- `RowBoundSingle`: `3 cuts(X,row,N) + 3 pushes(X,N) <= N + 9C+9` for the 6 single rows.
- `RowBoundTriple`: `cuts(X,(1,0),N) + 3 pushes(X,N) <= N + 9C+9`.

## Checks
`row_game.py D n WIN W`: one row of n pistons next to X, relative coordinates |u| <= D, rules = the GeomTrace axioms
(order, 3-tick spacing of involvements, F1, disj, BUD-delayed cut). It is a relaxation: non-piston blocks in the row are
ignored. Reward W*cut - slack has no positive cycle for single W=3 (n<=3), triple W=1 (n<=3); W=4 single and W=2 triple
have positive cycles, so 1/3 and 1 are tight. NE (acts must push) is NOT needed.

Closed-form potential for the single row (`row_potential.py`: 0 violations for n = 1,2,3). Psi = sum over row pistons of
psi, with xt = X's wait (2 right after a move), u = q.x - X.x, inv = q's wait before its next involvement, imm = q's
remaining immobile ticks after retraction, ext = extended and not yet cut:
- u >= 1: 3;  u <= -2: 0
- u = 0: 3 if ext, else 3 - max(0, inv - xt)
- u = -1: 0 if ext, else max(0, xt - max(inv, imm))
Per tick, `3 cut - slack <= Psi(t) - Psi(t+1)`. At most one piston needs the slack tick: (a) at u=0, not ready;
(b) at u=-1, ready, crossing. They cannot happen together (b needs the u=0 piston to move). 0 <= Psi <= 3n.
The triple row has no additive per-piston potential. It is not needed: see the shear reduction above. Check:
`row_game.py 4 2 "(1,)" 3` and `"(-1,)" 3` are VALID, so each single off-centre offset gets slack/3.

## TODO
1. (done, UM/RowSingle.lean) Define per-tick states (xt, inv, imm, ext, u) from a GeomTrace (last move or involvement before t, act intervals).
2. (done, UM/RowSingle.lean) Prove the one-piston step inequality (a finite case check on clamped u in {<=-2,-1,0,1,>=2}, small enough for
   `decide`) and the "at most one needy piston" lemma from inj + stepX. Then telescope over [0,N) and fix the
   boundary (acts with time < N <= cutT; X busy block sticking out at N): constant <= 9C+9.
3. (done) Triple row: shear reduction to the single row (UM/RowTriple.lean).
4. Bridge facts (Layer C): N0 enumeration, cut tick = power-loss tick (QC/BUD only delays), pushed => moves +x.
   Observer pulse-end retractions are NOT covered: F2 only allows moving cutters, so they must be absent or <= bnd.

## -x sticky pullers (UM/GeomPull.lean, research/minusx/REPORT.md) — proved, no sorry/new axioms
- `GeomTraceP`: GeomTrace fields + `pull`, `start`, `isRed`, `isSticky` (red/sticky/piston disjoint); F2: cutter is
  redstone, offs in N0 or (pull and offs = +ex); `pullStart`: start at pusher-2ex, start in pushed, no block at
  pusher-ex, pushed.length >= 2 -> sticky start. Pull `time` = its move tick, so F2 gives cut tick = pull tick
  (no QC/BUD delay before a pull; delayed pulls would need cut window [ext, time]).
- (a) `toG`: drop back-face attributions (bnd := |acts|) -> GeomTrace; `pass_red`:
  acts + 9 redPushes <= bnd + nBack + nR (3N + 3 rowK C) (row lemmas reused via `per_cutter`).
- (b) `back_le_pulls`. (c) `pull_gap`: two pulls with the same start are >= 6 apart (row order `order`, F1, busy;
  stickiness not used) -> `a2s_bound`: 6 a2s <= nS (N+5).
- (d) `pull_cert` (multipliers 18,6,6,6,5,18,1; Fo/Fs from `myren_bound`), `pull_bound`: 59|v| <= 18T.
  EXTRA hypothesis: pistons and redstone blocks periodic as classes (`PeriodicPUpTo`, `PeriodicRUpTo`). With total
  periodicity only, the totals-LP relaxation reaches 4/13 (pistons/redstone slower than sticky blocks).
