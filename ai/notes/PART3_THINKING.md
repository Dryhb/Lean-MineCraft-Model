# Part 3: every row holds a piston (2026-11-28)

Tags: [P] proved in Lean, [P'] proved but far rewording, [H] unproved. "fm" = flying machine.

## Pass 1: what the structure forces

1. Non-pistons that are forced anyway:
   - a power source (redstone block or observer): [P] from the two tracked NonPiston hypotheses (`nonPistonK3'_of`);
   - the block in front of the frontmost pusher (`front_push_first`, [P]). It may be the source itself, so these give
     m ≥ 1, not m ≥ 2 [P'].
2. Row coupling:
   - With slime, rows are coupled only through slime/honey in neighbouring rows (`entry_row`, [P]).
   - Without slime, in axis machines, rows are mechanically independent: every moved block is on its pusher's line
     [P'] (`entry_resolve` with no sticky block). So each row moves only by its own pistons, and rows interact only
     through power and block updates [P'].
3. A piston row powered from outside can advance on its own: the P/Q inchworm, simulated (Sim2Row) [P' (simulation)].
   A row made only of pistons gains nothing from the density bound: n = C gives back 4/13 [P] (arithmetic). So
   such rows are "free" for the bound but cost nothing either. The power for them must come from a source that also
   advances by v [H: power within distance 3 at every extension, `h03_radius` [P], so the source stays near the
   rows it drives].
4. Cascading forward (piston A's move updates piston B, which updates C, ...):
   - Updates alone never power a piston. Every extension still needs an emitter within L1 distance 3 at that moment
     [P] (`h03_radius`, `b3_ext_needs_power`). So a cascade saves sources only if one source sits in range of every
     piston in the cascade when it fires.
   - A cascade can trigger BUD-ed pistons (powered by QC but not yet updated) [P'] (f14 BUD, f13 QC). So one
     permanently placed source (a redstone block) can drive many pistons, as long as each one is in its 11-cell cone
     when it is updated (`h01_rs_cone`, [P]).
5. Single-source idea that fails: "the source is never in its own pusher's line". An observer directly in front of a
   piston, facing down, strongly powers a solid block above-front of the piston, which powers the piston through QC.
   So a single source can ride in its own pusher's line [H: path read off the power rules; not simulated].

## Pass 2: time and counting arguments for "≥ 2 sources"

6. At least 2 useful pistons per fm [H]: a piston never moves itself (its base stays during its own move:
   `g10_base_fixed`, [P]), so each useful piston is moved by another one. Per period there are therefore ≥ 2
   extensions by distinct pistons (or one extension plus one pull) [H].
7. Each of those extensions needs an emitter within distance 3 at its own tick [P] (`h03_radius`). With one source S,
   both pistons must be within distance 3 of S when they fire. That is a geometric constraint, not a contradiction:
   compact machines satisfy it [H].
8. Retractions need the power to stop (`b4_ret_needs_no_power`, [P]). With one redstone block (always on), each
   piston must leave S's cone between its extension and its retraction: S or the piston must move relative to the
   other every half-cycle. With one observer, the pulse lasts 2 gt and the observer must be re-updated, by the
   machine's own motion in the cell it watches, before each new pulse [H].
9. A counting lower bound that might work [H]: per period, each useful piston needs one "on" and one "off" edge of
   its power. A redstone block gives edges only through relative motion. Each relative motion is a move of S or of
   the piston, and S's own moves need a third mover, which needs power again... This suggests a regress for a single
   redstone block, but no regress for an observer (the pulse ends by itself). So the most promising statement is
   "a fm with one REDSTONE-BLOCK source and no observer is impossible" [H]; the observer case looks genuinely open.
10. Speed impact [H]: even if 1-source fms exist, all-piston rows bring no density gain and the source is the m = 1
    already counted. So in this case the bound stays |v|(13C − 12m + 11r) ≤ 4(C − m)T (slime-free) or
    |v|(13C − 12m) ≤ 4(C − m)T (slime), with m ≥ 1.

## Conclusion
No new rigorous gain in the every-row-has-a-piston case. Gains remain: front (slime and slime-free), back/rows
(slime-free), and m ≥ 2 when a row has no piston. Candidate next statement: "no fm whose only source is one redstone
block" (item 9). The background search (research/search2p1s) checks 2-piston + 1-source machines with slime.
