# UM.Speed — Myren's 80/13 b/s bound on the full engine (fresh attempt, 2026-11-26)

Target: `UM.Speed.SpeedBound` (Defs.lean): every `ValidFM s T v` has `13·|v|₁ ≤ 4·T`.
Valid = `WF s` (Inv + not handling), finite, ≥ 1 real block, period T reached with `ReachNZT` (no 0-tick),
end state = start state shifted by v (`Obs.Eq`).

| file | content | owner |
|---|---|---|
| Defs.lean | views, real/weight, cnt/phi/pot, Frame/Cov/Acct, Inv/WF, ValidFM, SpeedBound | main |
| Spec.lean | phases ph1/ph2/ph3 and the five lemma interfaces | main |
| Reduce.lean | `reduce : FrameSpec → InvSpec → P1Spec → P2Spec → P3Spec → SpeedBound` (+ `wf_ofList`) | agent A |
| Frame.lean, InvPres.lean | `frameSpec : FrameSpec`, `invSpec : InvSpec`, reusable engine-induction framework | agent B |
| Quiet.lean, P1.lean, P3.lean | cascade lemma (update cascades move nothing, lower no weight), `p1Spec`, `p3Spec` | agent C |
| Resolve.lean, Move.lean, P2.lean | resolver facts (≤12, nodup, pushable), moveBlocks spec, `p2Spec` | agent D |
| Check.lean (exe umcheck) | numeric falsification of P1/P2/P3/Inv on the test-bench cases | agent E |
| Final.lean | `speed_bound : SpeedBound` | main |

Accounting per tick: Acct 0 0 0 (ph1) ∘ Acct S P 0 (ph2) ∘ Acct 0 0 1 (ph3), S ≤ 12P.
Over the period: C·|v|₁ ≤ S, 3(S+P) ≤ C·T ⇒ 13|v|₁ ≤ 4T.
Why each participant gains exactly 3 and no weight drops in ph2 (needs NZ): see Defs.lean header and the
argument notes in the agents' prompts (sticky pull with a pushed block at p+2f always finalTicks it = 0-tick).

## STATUS 2026-11-27: PROVED
`UM.Speed.speed_bound : SpeedBoundI Inv''` (Final.lean), axioms propext/Classical.choice/Quot.sound, no sorry.
Valid = `Inv''` (InvPresMv.lean: BE/ticker bookkeeping J + idle + movedOK; every plain world is valid,
`inv''_of_ofList`) and not handling. `ReduceI` = Reduce for an invariant I → Inv.
Build safely: `systemd-run --user --scope -p MemoryMax=16G -p MemorySwapMax=0 lake build UM.Speed.Final`.
Lesson: generic `repeat' first | exact ...` tactic search blew memory on beTick/beFinalTick; explicit
`pres_bind`/`pres_ite` chains + `show` for do-join-points take 1 s (InvPresMv2D4a/b).

## DENSITY 2026-11-27: PROVED
`UM.Speed.densityBound3' : DensityBound3'` (DensK3J.lean): |v|₁ (C + 12 n) ≤ 4 n T (speed ≤ 80d/(12d+1) b/s,
d = pistons / real blocks), for ValidFMI Inv3' (Inv'' + LowOK: live BEs have progressO ≤ 1 + HasLv: mapped live
BEs have hasLevel; both hold in plain worlds `inv3'_of_ofList` and are preserved: InvLow*, InvHas*).
Class-restricted accounting: DefsK (AcctK, P1K/P2K/P3K), DensK1/DensK3 (p1K, p3K), P2K* (block events).
Power/strict: Strict3J `powerBound3'_of`, `strictBound3'_of` (13|v| < 4T for every moving machine) are proved
from the OPEN engine fact `NonPistonK3'` (an all-piston machine cannot move; needs a potential
|events| + 2·extended pistons and an invariant on queued retraction events).
POWER 2026-11-27: PROVED `powerBoundNP` (Strict3J.lean): with at least one non-piston real block (Myren's own
hypothesis), |v|₁ (13C - 12) ≤ 4 (C - 1) T. Strict bound left conditional on NonPistonK3' (user: not needed now).

## FILE MAP (after compaction, 30 files; superseded per-round files in lean/archive/speed_superseded/)
Defs, Spec (interfaces); Frame (engine induction framework), Quiet (cascades; incl. QuietX), Reduce (glue; incl. ReduceI),
P1, P3 (P3Core/Land/Beta/Loop merged), Resolve; P2Acq (P2Acq, P2Core, P2RetAV), P2Ev (P2Loop, P2Op, P2Ev), P2Split, P2Shadow,
P2Erase (P2EraseA..H), P2ExtAsm, P2Ret (P2RetPre..P2Ret), P2Final (P2ExtFinal, P2Final);
InvPres, InvMove (InvPresMv, InvPresMv2*), DefsK, Power, InvLow + InvLowEng (InvLowP, InvLow1..11), InvHasEng (InvHasP, InvHas1..11);
P2KBase (P2KAcq/Core/Shadow/Ev/Ext/Loop), P2KRet (P2KRetA..D, P2KRet, P2KFinal); Final, DensK3J, Strict3J; Check (exe umcheck).
Not deduplicated (too costly): real-block accounting P2* vs class accounting P2K*, Reduce vs DensK3J, and the three
engine-induction chains (InvMove / InvLowEng / InvHasEng), which differ in the relation but have relation-specific step lemmas.

## SLIME-FREE AXIS BOUND 2026-11-28: PROVED
`UM.Speed.slimeFreeBound` (SlimeFreeFinal.lean): |v|₁(13C + 11r) ≤ 4CT, r = rows (lines parallel to the travel
direction containing a block; = cross-section size). Speed ≤ 80/(13 + 11 r/C) b/s. See ../../SLIMEFREE_THEOREM.pdf.
Files: PullOne, PushRay, RearLemmas, DefsR, P2R*, P2RFresh, InvSlimeA/B, SlimeFreeA/T/B, SlimeFreeFinal.

## SLIME-FREE DENSITY BOUND 2026-11-28: PROVED
`UM.Speed.slimeFreeDensBound` (SlimeFreeDens.lean): |v|₁(C + 12n + 11r) ≤ 4nT for slime-free axis machines
(n pistons, r rows); one move record per tick serves the all-block class, the piston class and the rear count.
Implies slimeFreeBound (n ≤ C) and densityBound3' (r = 0). Corollary `slimeFreeDensBound_m`: with ≥ m non-pistons,
|v|₁(13C − 12m + 11r) ≤ 4(C − m)T (`dens_mono`). Row lemma `front_push_nonpiston`: a push by the frontmost piston
of its row moves only non-pistons. With NonPistonK3' (open) m ≥ 1 would hold for every moving machine.
- With slime: `densityBound_m` |v|₁(13C − 12m) ≤ 4(C − m)T (m non-pistons); `front_push_first`: the frontmost
  piston's push always moves the block in front of it, a non-piston (the per-row lemma needs slime-free).

## NON-PISTON (all-piston machines are static) 2026-11-28: PROVED FROM 2 TRACKED HYPOTHESES
NonPiston.lean. Tracked hypotheses (Props, passed as arguments h1 h2, never axioms):
  `PistonOnlyStep` (an all-piston state, carried blocks included, stays all-piston for a tick),
  `UnpoweredStep` (such a tick makes no piston extended; if no extended piston is lost, no real block moves).
Proved: `allPiston_static`, `nonPistonK3'_of` (NonPistonK3'), `strictBound3'_tracked` (13|v| < 4T for every moving
machine), `powerBound3'_tracked`, `slimeFreeDens_tracked`: |v|₁(13C − 12 + 11r) ≤ 4(C − 1)T for moving slime-free
axis machines. Discharging the hypotheses = engine inductions (plan: RE ∧ "no new extended piston unless a source
exists" ∧ "no BE created ⇒ quiet", template InvEmit).

## FRONT-PISTON CASES 2026-11-28 (RowCases.lean, PROVED)
`front_cases`: a non-empty move of the frontmost piston of its row (slime-free) is F1 (facing d, push: only
non-pistons of its row move), F2 (facing d, pull: the single non-piston p+2d), B1 (facing −d, push: a ray moves
backward), B2 (facing −d, pull: the single block p−2d moves forward), or S (sideways). Cargo case: `CargoSwap cargo`
(open REQUIREMENT: swapping a never-acting retracted piston for glass keeps a valid machine with the same T, v) and
`cargo_gain` (proved from it: the bound holds with m + 1).

## ONE-ROW MACHINES 2026-11-28 (OneRow.lean)
`oneRow_core` [P]: rank argument (rearmost pusher needs a block behind it, which can be neither pushed nor pulled
through the non-sticky pusher; then the frontmost block can only be pushed). `oneRow_power` [P]: in a world whose
off-row cells are signal-free, a powered piston facing along the row has a non-air cell behind it.
`oneRow_static` [P from TRACKED `OneRowBridge`]: a horizontal one-row machine (slime allowed, axis moves) does not move.
Bridge = order of blocks fixed, every block advances, forward moves = push by a lower-rank forward piston or pull by a
higher-rank backward sticky with only sticky blocks between, pushes happen with signal-free off-row cells.
- `entry_resolve` / `entry_row` [P] (Entry.lean, slime allowed): every block a resolve moves is on the push line
  through the start cell or on a line through / next to a sticky block. `oneRow_ray` [P] (OneRowRay.lean): in a
  one-row world every moved block is on the piston's facing ray. Still [H] in OneRowBridge: block order fixed over
  the period, every block advances, sticky-between for pull chains, off-row signal-free at push time.
- `noPiston_static` [P] (NoPiston.lean, no hypothesis): a valid machine without pistons (world and carried) does not
  move (phase 2 changes nothing tracked, phases 1/3 create no real cell, shift argument).
- `pistonFreeRow_two` [P] (SideRows.lean): a moved non-piston block off the pusher's line comes with a different
  slime/honey block in a neighbouring row; `twoNonPiston_bound` [P]: m ≥ 2 ⇒ |v|(13C − 24) ≤ 4(C − 2)T.
