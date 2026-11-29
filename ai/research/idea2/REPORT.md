# Idea 2 (power-source locality): K, accounting, Lean   (scripts: enum.py, ext.py here)

## Goal 1. K per source (enum.py re-implements State.lean signalAt/hasSignal/pistonSignal + Block.lean
## signal/directSignal/conductor line by line; radius 3, all placements, any piston facing allowed)
- Powered piston positions are generated only by cells touching the source or one conductor next to it
  (conductors never relay: directSignal of a conductor/redstone block is 0), so searching all subsets of
  the 6 neighbours of the source (x all 6 observer facings) is exhaustive.
- **Redstone block: K = 11** (no conductors needed): 6 face neighbours (weak 15 on every face, facing
  excluded only for the one direct side, always avoidable) + 5 quasi-connectivity cells (R+2down, R+down+4 horiz).
- **Observer: K = 10** (all 6 facings, conductor c = cell behind it): the 6 neighbours of c minus the
  observer's own cell = 5 direct, + 5 quasi cells c+2down, c+down+horiz. So IDEAS' "K = 11" is one too high
  for observers (it is exact for redstone blocks only). Conductor-relaying adds nothing beyond K_rb.
- Extension in one tick (ext.py): distinct non-extended pistons, front cell air (no push), facing chosen
  so that it is still powered: **10 for both** sources (achieved: observer config above; redstone block
  loses c+down whose 6 neighbours are all occupied). An 11th (redstone) needs a piston to push a neighbour
  (e.g. up into R, moving the source, or into a not-yet-extended piston): block-event order dependent, so
  K_ext in {10, 11} for redstone, = 10 for observer (pushing variants for the observer's 10th not checked beyond K=10 upper bound).
  Upper bound usable in the accounting: K = 11 (safe).  Sources adjacent to each other are a free-for-all
  but a piston is counted once, so per-tick extensions <= K * (#sources) regardless.

## Goal 2. Accounting (check of 6.1528)
Per period T: pushes needed >= C*s/12 per tick (displacement, <=12 blocks per act); extensions per tick
<= K*m_src (m_src = sources present and not moving at the event; moved blocks are moving_piston and emit
nothing, so a source sits in ONE cell per tick); m_src <= m = C-n.  With d = n/C, s = speed (blocks/tick):
 s <= 12K(1-d) and s(12d+1) <= 4d  =>  s^2 - (13K + 1/3)s + 4K <= 0.
  K=10: s <= 0.307631 -> **6.15263 b/s**;  K=11: 0.307637 -> **6.15274**;  K=12: 6.15283;  K=22: 6.15305; (80/13 = 6.15385).
So the quoted 6.1528 is the K=12 value (a valid but slightly weak rounding up); true K=10/11 gives 6.1526/6.1527.
Gain over 80/13 is ~0.0011 b/s, essentially K-independent (K->inf gives 80/13): the idea is real but negligible.
- Per-tick count suffices: only the SUM over a period is used (sum_t P_t <= K*m*T), so a source may serve
  pistons in successive ticks; no positive per-source rate needed. Positive source density is forced by
  C*s <= 12*K*m_src*T (any s>0 needs m_src>0; quantitatively m/C >= s/(12K)).
Extra assumptions the accounting needs (flag these):
 A1 Acts are EXTENSIONS. Sticky retractions pull blocks with no signal event. Each pull is preceded by an
    extension of the same piston, so counting both, moved blocks <= 12*(2*P_ext): replace K by 2K (6.15305 at K=11).
    Still < 80/13. If PistonTrace acts mean "any piston push or pull" the axiom must be stated for extensions only.
 A2 Only observers/redstone blocks emit (true in the E1 block set: lamp/note/etc. don't), and a powered
    observer needs its powered flag set at event time; pistonSignal is re-checked when the block event runs
    (needs: signal at EVENT time, not at the neighbour update time).
 A3 One piston extends <= once per 3 ticks (busy axiom, already in PistonTrace) and counted once even if
    several sources reach it; sources are real blocks counted in m (hence m_src <= C-n: sources are non-pistons).
 A4 Locality bridge lemma in the engine: "extension at tick t => exists a non-moving source block within L1
    distance <= 3 (observer: <= 3; RB: <= 2) at event time". Not proven; the idea does NOT fail but its
    gain is ~1e-3 b/s.  Also moving sources between block-event rounds of one tick only lose signal, never gain.

## Goal 3. Lean: lean/UM/MyrenSource.lean (compiles with `lake env lean`, no sorry; not added to UM.lean)
SourceTrace extends PistonTrace with isSrc, srcNonPiston, K and axiom perTick: acts at tick t <= K*(#sources).
Proved: apref_le, nS_le (sources+pistons <= C), source_bound (C*|v| <= 12*K*nS*T), strict_bound
(13|v| < 4T for T>0, via density_bound). The quantitative quadratic is NOT in Lean: the two integer
inequalities (density_bound and source_bound) are the certificate; closing to 6.1527 needs the real quadratic
(polyrith/nlinarith not available: no Mathlib).
