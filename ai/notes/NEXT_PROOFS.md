# Next proofs (queued 2026-11-28, user request; not started)

1. Phase-2 lemma (lift the event of `pistonFreeRow_two` to its tick start, no assumption):
   "a non-moving real non-piston world cell at any moment of phase 2 (no 0-tick) was a real non-piston cell at the
   tick start, or is a moving cell". Plan: copy InvEmit.lean (relation RE) with predicate
   npB st := realBS st ∧ ¬pistonT st.btype ∧ ¬st.isMoving; allowed writes OK := npB new = false ∨ site =
   finalTickPlace, plus observer/lamp/note/trapdoor toggles (updateShape_val-style lemma: result has the input's
   btype). Then glue: the resolve in triggerEvent runs at such a state, so q and y existed at the tick start;
   `two_lift`/`many_lift` finish. Alternative using block conservation: counts are only known at tick boundaries
   (`counts_const`), so an intermediate-state relation is still needed.
2. A fm needs ≥ 2 pistons, all facing ±d (d = travel direction) for the useful ones:
   - ≥ 1 piston: `noPiston_static` [P].
   - ≥ 2: with one piston P, P never moves itself (`g10_base_fixed`: base not in its own toPush), so P's cell is
     never written except by P's own extension/retraction states -> P's position fixed over the period -> shifted
     copy impossible (fin_shift on the single piston cell). Needs: "the only piston's cell keeps a piston-or-moving
     state of that piston" (engine induction, InvRet-like) and "no other block moves P".
   - Facing: in axis machines a piston facing sideways only extends into air (AxisStep forbids non-empty sideways
     moves) [P' from AxisStep]; state "useful pistons face ±d".
3. No fm whose only source is one redstone block R (user: "feels true"):
   - R is always on; a piston powered by R stays powered while in R's cone (`h01_rs_cone` [P]: powered piston in
     the 11-cell cone of R when R is the only emitter).
   - Each useful piston must extend and retract each period: retraction needs no power (`b4`), so between its
     extension and retraction it must leave R's cone: relative motion of R and the piston.
   - R moves only by being pushed/pulled. Pusher A of R is powered (only by R) at that moment: R must be in A's cone
     but on A's push line... QC/side paths: check which cone cells of R lie on A's push ray (rsOff vs ray offsets):
     R at A + k·f with A in R's cone means A − R = −k·f ∈ rsOff: k = 1 (front neighbour, excluded by pistonSignal
     facing rule) -> R can never be PUSHED by a piston it powers [likely P-able via oneRow_power-style lemma].
     Pull: puller B retracts R (B unpowered, B ∉ cone or out of range): possible -> need more.
   - Then: a counting/regress argument (who moves R, who moves the pistons) – open.

## Progress 2026-11-28 (session 2)
- Item 1: `rsk_phase2` [P] (Speed/InvSticky.lean): no new slime/honey cell appears in phase 2 without a 0-tick.
  Still missing [H]: the link "a block of the piston-free row moves during a tick ⇒ some resolve at an intermediate
  state u of that tick has it in toPush", and RSk from the phase start to that u (needs a trace of intermediate
  states). Toggle writes (lamp/note/trapdoor/observer) make the same lift for a non-sticky q harder (old state needed).
- Item 3 BIG ISSUE: "the redstone block R is never pushed by a piston it powers" is FALSE with slime: piston at p
  facing f, slime at p+f, R on top at p+f+up; R powers p by quasi-connectivity (R is next to p+up), and the push
  drags R along with the slime. So the regress argument fails; no proof path yet.
- Search done: 4×2×2, 3×3×2 (≤ 3 slime), 6×2×1 (≤ 4 slime), 233 M configs: no 2-piston 1-source fm (research/search2p1s/RESULTS.md).
- Item 3 RESOLVED (false in general): `UM.OneSource.f_one_rs_fm` [P] (lean/UM/OneSourceFM.lean, decide +kernel):
  a 3-piston VERTICAL fm whose only source is one placed redstone block (climbs 1 block / 9 gt, no 0-tick;
  world compared on a box, not the full Obs). Search research/search3p1rs: 57 hits in 3×3×1, all vertical.
  Open [H]: horizontal fms with one redstone block; "2 pistons need 2 sources" (233 M configs, 0 hits).
- Item 1: helper agent proved `pistonFreeRow_bound2` (Speed/Lift2.lean) from one tracked hypothesis FrozenTick;
  proof of FrozenTick in progress.
- Item 1 update: `frozenTick_of` [P] (Lift2.lean): FrozenTick from FrozenPh2 (phase 1 `qs_blkRefl`, phase 3
  `ph_blkRefl`, tick assembly). Remaining [H]: FrozenPh2 (block-event phase), in progress (helper agent).
- DONE 2026-11-29: item 1 `pistonFreeRow_final` [P] (Lift2*.lean, no hypothesis beyond axis-only moves);
  item 2 `onePiston_static` [P] (InvOneP.lean + OneP.lean: a fm needs ≥ 2 pistons). Not done: "useful pistons face
  ±d" (only [P'] via AxisStep); horizontal one-redstone-block fm question [H].
- DONE: `ext_facing_pm` [P] (Speed/Facing.lean): extensions that move something face ±d in axis-only events (pulls: same
  argument inside `pull_frozen`, not extracted). Item 3 PAUSED (research/ITEM3_ONE_SOURCE.md).
- DONE: `pull_facing` [P] (Facing.lean): the pull half.
