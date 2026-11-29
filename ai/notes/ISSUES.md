# Draft GitHub issues (open problems), one per section

## [H] Discharge `PistonOnlyStep` (all-piston states stay all-piston)
File `ai/lean/UM/Speed/NonPiston.lean`. Engine invariant, InvSlimeA template with predicate "piston or non-real".
Unlocks `strictBound3'_tracked` (13|v| < 4T) together with `UnpoweredStep`. Labels: engine-invariant, medium.

## [H] Discharge `UnpoweredStep` (no extension without power; no lost extended piston ⇒ nothing moves)
File `NonPiston.lean`. InvEmit-style relation for extended pistons + the retraction-event queue. Labels: engine-invariant, hard.

## [H] Discharge `OneRowBridge` (one-row machines are static)
File `OneRow.lean`. Parts: block order invariant along the row, off-row signal-free invariant, pull-chain stickiness
(resolver lemma like `oneRow_ray`). Labels: engine-invariant, hard.

## Front block of the frontmost pusher: lift to the start state
`front_push_first` gives a non-piston at an event; lifting it (like `pistonFreeRow_final`) adds +1 to m in
`pistonFreeRows_combined`. Labels: medium.

## Rear-row term for machines with slime
`slimeFreeBound` uses single-block pulls (slime-free). Idea: count slime needed to attach rear blocks. Labels: research.

## Useless-piston tracking
Design in `ai/notes/TRACKING_IDEAS.md` (orbit closure of acting pistons, marked class accounting). Labels: research, large.

## Horizontal fm with one redstone block / "2-piston fm needs 2 sources" (paused)
`ai/research/ITEM3_ONE_SOURCE.md`. Labels: research, search.

## Full `ValidFMI` statement for `f_one_rs_fm`
Needs "cells outside a box stay air along the run". Labels: model-fact, medium.
