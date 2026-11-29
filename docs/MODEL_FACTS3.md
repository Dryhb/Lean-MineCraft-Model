# Model facts, round 3: 50 hard facts aimed at future proofs

Round 1 checked single mechanics; round 2 general geometry. Round 3 collects facts that are **true in the
model** (derived from reading Engine/State/Resolver, several checked numerically) and that could become
**lemmas for the next theorems**: the power-locality bound (idea 3, "K"), the slime case R1, a 0-tick-tolerant
speed bound (round-2 fact 50), and translation invariance. Each entry: statement, *use*, *route*.

Notation: S = toPush of a successful resolve, k = |S|, pd = push direction, p = piston, d = its facing.
- An *emitter* is a redstone block or a powered observer.
- A *row* of S is a maximal line of S parallel to pd.
- NZT = no `finalTickPlace` in the tick.
- (G) = for every state. (C) = concrete kernel run.
- WF = well-formed: every head has a fitting base (extended piston or moving base) behind it, and note-block
  instruments are up to date. Plain worlds and every engine-reachable state are expected to be WF (fact 40).

## A. Power locality and the K / L numbers  (for the power bound: idea 3)
1. **(G) Redstone cone.** If the only emitter is a redstone block at c, then `pistonSignal p f` implies
   p ∈ C_rs(c) = the 6 neighbours of c ∪ {c+2·down} ∪ {c+down+h : h horizontal}. |C_rs| = 11.
   *Use:* K_rs ≤ 11. *Route:* hasSignal_congr (round 2) + case split on the 13 terms of `pistonSignal`.
2. **(G) Observer cone.** If the only emitter is a powered observer at c facing f, let b = c−f (its output cell).
   - If b is not a conductor, the powered pistons are ⊆ {b, b+down}.
   - If b is a conductor, they are ⊆ (N(b) \ {c}) ∪ {b+2·down} ∪ {b+down+h}, which has 10 cells.

   *Use:* K_obs ≤ 10.
3. **(G) Power radius.** `pistonSignal p` implies an emitter within L1 distance 3 of p, and within distance 2
   when that emitter is a redstone block. *Use:* the "locality bridge" the power bound needs.
4. **(G) Additivity.** The set of powered pistons is the union of the cones of the individual emitters (with the
   conductors of the world): sources never interact. *Use:* per-source counting.
5. **(G+C) The cones are tight.** (Corrected 2026-11-28.)
   - All 11 (redstone) / 10 (observer) cone cells can hold powered pistons at once.
   - With free heads (base and head cells disjoint), at most 10 pistons fit around a redstone block: every neighbour
     of c+down is c or a cone cell. This matches the earlier K_rs = 10. The original "K_rs = 11 with disjoint heads"
     was wrong.
   - Conductors never relay: a powered conductor gives no strong power (`directSignal` = 0 off observers), so
     cones never chain.
6. **(G) Direct trigger set.** In a WF world with no note block, writing one cell c with flags 3 (old and new state
   of c not a piston, head or powered observer) queues piston events only at the 6 neighbours of c. Note blocks extend this to distance 2: a toggled
   note block re-updates its own neighbours.
7. **(C) L lower bounds.** Explicit worlds where switching one source on gives this many pistons extended at the
   same time (witnesses: testing/tools/lnumbers_results.txt):

   | source | all facings | W/E facings | E only |
   |---|---|---|---|
   | redstone block | 10 | 10 | 8 |
   | observer, glass trigger, best facing | 9 | 9 | 8 |

   Exact optimality is open, so only these lower bounds are claimed.
8. **(G) No new emitter during the event phase (NZT).** Every emitter present at some point of phase 2 was
   already an emitter at its start. Redstone blocks and observers only appear by landing (phase 3) or by
   `finalTickPlace`; observers turn on only in phase 1. *Use:* fixes the set of sources for a whole phase.
9. **(G) Extensions per tick.** Under NZT, the successful extension events of one tick are at most
   Σ over the emitters at the start of phase 2 of |cone| ≤ 11 · #emitters. Each extension re-checks its signal
   at event time, so cones (fact 4) and fact 8 apply. *Use:* P ≤ 11·m·T, the core of idea 3.

## B. Block-update budgets (exact counts from the code)
10. **(G) Updates of one extension.** An extension event pushing k blocks issues directly, before cascades:
    - exactly 6(k+2) neighbour updates: k + 1 multi-updates from `moveBlocks` and 1 from `pistonExtended`;
    - 6(k+2) + 6v shape updates (k + 1 moving writes, 1 base write, v vacated cells).

    *Route:* a ghost counter on `addAndRun`.
11. **(G) Vacated cells = rows.** An extension vacates exactly rows(S) − 1 cells (the arm cell p+d absorbs the
    row of the head). A pull vacates exactly rows(S). Checked on 5 worlds: (2 slimes + 8 attached → 4),
    (5-block line → 0), (slime + 2 attached → 2), (1-block pull → 1), (slime + 1 attached pull → 2).
    *Use:* ties the HashMap order to the "rows" quantity of `slimeFreeBound`.
12. **(G) HashMap irrelevance.** If every extension of a tick has rows(S) ≤ 2 and every pull has rows(S) ≤ 1
    (in particular every slime-free tick), then each vacate loop runs over ≤ 1 cell, so the HashMap order
    cannot matter.
13. **(G) Translation invariance (sharp form).** Under the hypothesis of fact 12 and no "hashmap treeify"
    out-of-scope, Step commutes with shifts by any v. Ingredients: round-2 fact 36 (resolver) + fact 12 + every
    other engine function uses positions only through `rel` and equality. *Use:* round-1 fact 45 in (G) form.
14. **(G) Fan-out of one push.**
    - A slime-free extension of k blocks queues at most 4k+6 new piston events: the 4(k+1) side cells of the line
      p..p+kd, plus p−d, plus p itself.
    - It schedules at most 4(k+1)+2 observer ticks.

    *Use:* bounds how far one push can trigger others in the same tick.
15. **(G) Updates of one retraction.**
    - Non-sticky: 12 neighbour and 12 shape updates.
    - Sticky pulling m ≥ 1 blocks: 6(m+1) neighbour and 6(m+1) + 6v shape updates (v = vacated cells).
    - Sticky with nothing pulled: the same as non-sticky (12 and 12).
    - If the head is still moving (0-tick), add at most 7 neighbour and 6 shape updates for its `finalTick`.
16. **(G) Cascade locality (WF).** Every cell written during one block event is a moved cell (source or
    destination), the piston, its arm, or a lamp / note block / trapdoor / head / piston base adjacent (L1 = 1) to
    one of those. Lamp, note and trapdoor toggles change no signal (fact 41), so they stop the cascade.
    WF is needed: a line of unsupported heads collapses in one cascade at unbounded distance.

## C. Structure geometry (for R1, the slime case)
17. **(G) Connectivity.** S is face-connected and contains the start cell (p+d, or p+2d for a pull).
18. **(G) Glue closure.** For x ∈ S sticky and a neighbour y with canStick(y, x), y not air, y ≠ p and y
    pushable from that side: y ∈ S. Every slime structure is moved whole, or the push fails.
19. **(G) Span.** Every cell of S is within L1 distance 11 of the start cell, so every cell touched by an event
    is within L1 distance 13 of p.
20. **(G) Resolver locality.** `resolve s p d e` depends only on the cells within L1 distance 13 of p.
21. **(G) Terracotta is only pushed.** If glazed terracotta is in S at x, then x − pd ∈ S, or x is the start of a
    push. It is never added sideways, by a sticky chain, or as the start of a pull.
22. **(G) Uniform motion.** All block entities created by one event have the same `dir` and `extending`; they
    sit exactly at S + pd (plus the arm for an extension). Destinations = S shifted by one cell.
23. **(G) The arm is never in a pull.** For a retraction, S contains neither p nor p+d: the arm is made air before
    `resolve`.
24. **(G) Rows and stickiness.** In a slime-free world rows(S) = 1 for every push (round-2 fact 1). If rows(S) ≥ 2,
    S contains a slime or honey block. *Use:* the case split for R1 — slime-free gives `slimeFreeBound`, and
    rows ≥ 2 needs a sticky block.
25. **(G) Honey/slime separation.** No sticky chain or branch uses a slime–honey contact: every adjacency used to
    add a cell has canStick = true. So a structure's sticky core is all slime or all honey per connected
    component of sticky contacts.

## D. Timing and busyness (for a 0-tick-tolerant speed bound)
26. **(G) Myren's busy axiom, model form.** Under NZT, two successful extension events at the same base cell are
    ≥ 3 ticks apart. The extended base stays immovable until its retraction; the moving base lands in phase 3 of
    tick t'+2, so the next extension comes in tick t'+3 or later.
27. **(G) Per-tick event cap.** A piston cell hosts at most one successful extension and one successful retraction
    per tick, even with 0-ticks. A non-sticky piston can extend and retract in the same tick without logging a
    0-tick placement: its head BE is a source, finalTicked to air.
28. **(G) Moving-block lifetime.** Under NZT, a non-source moving BE created in tick t (phase 2) lands in phase 3
    of tick t+2. Its cell is immovable from creation to landing, so it is pushed again in tick t+3 at the earliest.
29. **(G) 0-ticks only change timing.** Every `finalTickPlace` writes `updateFromNeighbourShapes(be.moved)` at
    be.pos, the destination the block was moving to: a 0-tick never puts a block somewhere it would not have
    landed. *Use:* a 0-tick-tolerant speed bound only needs to account time, not position.
30. **(G) 0-tick saving.** A block placed by `finalTickPlace` in tick t had its BE created in tick t, t−1 or t−2
    (progressO < 2), so it becomes pushable 1 to 3 ticks earlier than a normal landing.
31. **(G+C) 0-tick chains.** With k 0-ticks in one tick a block can move up to k+1 times in that tick (round-2
    fact 24 shows 2). Each extra move costs one `finalTickPlace`, so moves ≤ ticks·1/3 + zeroTicks per block.
    *Use:* candidate accounting for SpeedBound0.
32. **(G) Event phase terminates.** A failed event changes no cell and queues nothing (round-2 fact 9 +
    recheck = no-op on an extended base). So the events run in phase 2 are ≤ |E₀| + 2·N·(4·13+6), where E₀ is the
    queue at phase start, N the number of pistons (including moving ones), and 4·13+6 bounds the fan-out of fact 14
    (k ≤ 12). For slime structures use the fan-out of the whole structure instead.

## E. Phase discipline and invariants
33. **(G) Phase roles.**
    - Piston events run only in phase 2.
    - Writes with site `landing` / `landingAir` happen only in phase 3.
    - Observers power on only in phase 1.
    - Lamps turn off only in phase 1.
34. **(G) Empty update stack.** After every top-level engine call, `upStack = [] ∧ upAdded = [] ∧ upCount = 0`
    (the `finally` of runUpdates). So Obs.upEmpty always holds between ticks.
35. **(G) Event queue.** After phase 2 the event queue is empty (or oos). Between ticks it holds only events queued
    in phase 3 (updates from landings).
36. **(G) Pending-tick window.** Between ticks every pending scheduled tick has trigger ∈ [gt+1, gt+4]: observers
    schedule +2 and lamps +4. All due ticks of a phase share one trigger time, so the "mixed trigger" oos never
    fires on reachable states.
37. **(G) Observer timer.** If initially every powered observer has a pending tick at its cell, this stays true
    forever (moved powered observers are reset on landing, round-2 fact 26). So observer emitters are transient.
38. **(G) Observer duty cycle.** Under fact 37, a stationary observer is powered at the end of at most 2 of any 4
    consecutive ticks. *Use:* halves the observer emitter supply in fact 9.
39. **(G) BUD persistence.** Piston events are queued only by `checkIfExtend`, which runs only from `neighborChanged`
    and `onPlace`. A QC-powered retracted piston that gets no neighbour update and is not placed stays retracted
    forever.
40. **(G) Piston–head pairing (WF is invariant).** In every state reachable from a WF state:
    - every head has a fitting extended base or a moving base behind it;
    - every extended base has its head, or a moving head BE, in front.

    Round-2 fact 27, completed with a proof route: heads appear only by landing, which checks `headSurvives`;
    extended bases change only through their own retraction, which removes the head right after.
41. **(G) Inert toggles.** Lamp `lit`, note-block `powered` / `note`, and trapdoor `open` / `powered` never affect
    any signal: none of these blocks emits, and their conductor status does not depend on their state.
42. **(G) Real-block conservation (WF, NZT).** The number of real blocks (`View.real`) and the number of pistons
    (bases, moving bases, carried pistons) are the same before and after every tick. Popped blocks don't exist;
    bases break only when a head is removed, and WF excludes that. Also check whether `Qs.real` of the speed
    proof already gives it.
43. **(G) Slime count.** The number of slime blocks (world + live BEs carrying slime) is constant across a WF tick
    (count version of round-1 fact 44). Same for honey.

## F. Flying-machine level
44. **(G) Center of mass.** Over one period, Σ over real blocks of the position changes by exactly
    Σ over events Σ_{x∈S} pd = C·v. Each event shifts its S by one cell; nothing else moves. Statement-level
    form of `S ≥ C|v|`.
45. **(G) The axis condition is automatic for rows.** In a slime-free machine every pushed and pulled block moves
    along its piston's axis (round-2 fact 1 + `pullOne`). So `AxisStep` of `slimeFreeBound` holds when all pistons
    face ±d: it is a hypothesis about piston facings only.
46. **(G) Slime-free ⇒ per-tick hypotheses.** QS at the start gives `SlimeFreeS` and `SlimeFreeBE` at every tick
    (`slime_ph1/2/3`, round-1 fact 44). This removes the per-tick hypothesis of ReachAx (the R1 setup in HANDOFF).
47. **(G) Dichotomy for R1.** Every ValidAx-shaped machine either is QS (slime-free everywhere, so
    `slimeFreeBound` applies) or contains a real slime or honey block in its start state, which is a non-piston
    (so `powerBoundNP` applies). Trivial logically; the content is that "contains a slime" is decided at the start.
48. **(C) Translation of a 2-row machine.** A concrete machine whose pushes all have rows ≤ 2 behaves identically
    at offset (2^16+1, 0, 0), even though the HashMap buckets differ there (fact 12, checked against the 2^22 period
    of round-2 fact 40).
49. **(G) Per-source speed form.** Combining facts 9 and 44: in an NZT flying machine with m non-moving emitters
    per tick, C·|v| ≤ S ≤ 12·P ≤ 12·11·m·T. Together with `densityBound3'` (m ≤ C − n) this gives the 6.1527 b/s of
    research/idea2. The statement is the inequality; the speed is arithmetic.
50. **(G) Observer-free machines exist in principle.** Round-2 fact 49 ("every flying machine has an observer")
    is probably false: 1.8-era BUD flying machines used redstone blocks and slime only. The model fact to prove
    instead is fact 39: without observers, every extension needs a neighbour update caused by an earlier write,
    so the event graph of one period is a chain started by landings.

## Notes
- Checked numerically today: fact 11 (5 worlds). Everything else comes from reading the code; each entry gives
  the line of reasoning.
- The exact counts in 10 and 15 come from the setBlock flags: 324 and 276 send no neighbour update, 82 / 276
  suppress shape updates, 67 and 3 send both. Treat them as "≤" if a ghost counter shows a degenerate case
  (a write that changes nothing).
- Highest value for the next proofs:
  - power bound: 1–4, 8, 9;
  - R1: 17, 18, 24, 46, 47;
  - 0-tick bound: 26–31;
  - translation: 11–13.

## Status (2026-11-28): all 50 attacked, results in `lean/UM/ModelFacts3.lean` (builds in ~40 s, no sorry, standard axioms)
- **Proved (G), 12:**
  - Power: 1 (redstone cone, 11 cells), 2 (observer cone: b, b+down, or the cone of b minus c when b is a
    conductor), 3 (an emitter within L1 distance 3 of every powered piston, any world), 41 (inert toggles, via a
    general signal-congruence lemma).
  - Cones: 5b (the piston below a redstone block has no free head cell, so K_rs = 10 with heads).
  - HashMap and structures: 12 at the HashMap level (a slime-free extension has an empty vacate loop for every
    HashMap order), 23 (the arm is never pulled), 24 (two rows in one push force slime or honey in the world).
  - Engine: 34 (already in the repo as `ru_idle`), 35 (the event queue is empty after phase 2).
  - Slime case: **46**, `slimeFreeBound` with slime-freeness assumed only at the start. This removes the per-tick
    hypothesis of ReachAx (HANDOFF next step 1, first half). 47 is the R1 dichotomy, logically trivial.
- **Kernel-checked concrete, 4:**
  - 5a: the cones are tight.
  - **7**: L witnesses. Redstone 10/10/8, observer 9/9/8 pistons extended at the same tick; all 21 witness lines of
    lnumbers_results.txt were rechecked, the 6 maxima are in the file.
  - 11: vacated = rows − 1 (push) or rows (pull), on 5 worlds.
  - 48: the flying machine behaves exactly shifted at offset 2^16 + 1.
- **Statement corrected, 1:** 5 (see above).
- **Not proved, 33, with reasons:**
  - **Update counts:** 10, 14, 15 need a ghost counter. Updates are not recorded in `St`, and the model files must
    not be edited, so this needs an instrumented copy of the engine plus an equivalence proof.
  - **Engine-wide invariants or inductions** (each InvSlimeA-sized or more): 6, 8, 9, 13, 16, 26–33, 36–40, 42–45, 49, 50.
  - **Resolver internals** (connectivity, closure, span, locality, terracotta, separation): 17–21, 25. The
    induction is like round-2 fact 36 but needs span bounds first.
  - **Other:** 22 (uniform motion of the BEs of one event) needs the moveBlocks loop invariants of P2RLoop restated.
    4 (exact union form) is subsumed for locality by 3 and not done.

## Follow-up (2026-11-28): conservation, lifetime / busy rule, and 10 facts for speed-bound proofs
All files build, with no sorry and only the axioms propext, Classical.choice and Quot.sound.

New engine invariants (UM/Speed), each one induction over the whole engine:
- `InvProg.lean` (`rp_ph1`, `rp_phase2`): in phases 1 and 2, block-entity progress is frozen. Only `finalTick` sets
  it to (2,2), and new block entities start at (0,0).
- `InvEmit.lean` (`re_phase2`): in phase 2, no emitter appears except through a `finalTickPlace`.

**Item 2: conservation** (`ModelFacts4.lean`)
- `c42_no_dup`: over any no-0-tick run from a valid state, the number of real blocks never increases.
- `c42_machine_const`: along a flying machine's period, every state has exactly C real blocks.
- `c42_deletion` (concrete): deletion *is* possible. A headless extended piston that retracts deletes the block in
  front of it, with no 0-tick. This is the game's bedrock-breaking mechanism, from a plain valid world.

**Item 4: lifetime and busy rule** (`ModelFacts5.lean`)
- `c28_tick_law`: within one tick, a live block entity advances ≤ 1 step, and one created in the tick ends it at
  progress ≤ 1. A block lands in phase 3 only if it had progress ≥ 2 at the start of the tick.
- `c28_no_early_landing`: a block entity created in tick t and alive at its end does not land in tick t+1.
  So a moving block is in flight through ticks t and t+1.
- `c26_busy_aggregate`: Myren's three inequalities, stated as a reusable theorem:
  S ≤ 12P, C·|v| ≤ S and 3(S+P) ≤ C·T.
- `c26_busy_cell` (`ModelFacts7.lean`): **the per-piston busy rule, at tick boundaries.** From a valid state, over two
  in-scope ticks with no 0-tick in the second: if cell p holds a retracted piston at the start of tick t but not at its
  end, it does not hold one at the end of tick t+1 either. So after a piston leaves its retracted state (by extending,
  retracting or being pushed), it cannot extend again from a retracted state before tick t+3.
  - The proof uses two new engine invariants, `InvRet.lean` (`rr_phase2`: no retracted piston appears in phase 2
    without a 0-tick) and `InvLive.lean` (`rlv_*`: block entities are never revived and keep `hasLevel`). It also
    uses `c28_tick_law`, `Ph`, and the `Inv` map fields.
  - Scope: the statement is about the retracted *state*, so headless extended pistons are not covered. They can be
    re-triggered without retracting, which is the bedrock-breaking setup.

**The best 10 for later speed-bound proofs** (`ModelFacts6.lean`)
- B1 `b1_pot_le`: weight ≤ 3 per real block.
- B2 `b2_transient`: any no-0-tick run that loses no block has 13·Δφ ≤ 4(T+3)·C. This is a speed bound with no
  periodicity needed.
- B3 / B4: an extension succeeds only if the piston is powered when the event runs; a retraction only if unpowered.
- B5 `b5_cone`: exact power cones with any number of sources.
- B6 `b6_count`: powered pistons ≤ 13·#emitters.
- B7: block entities are created only in phase 2.
- B8: phase 1 moves nothing.
- B9: phase 3 only lands blocks of progress ≥ 2.
- B10 `b10_no_new_emitter`: no new emitter during phase 2 without a 0-tick.
- B5, B6 and B10 together are the pieces the power-bound idea (P ≤ 11·m·T) needs. What is still missing is the count
  of successful extensions per tick: "≤ 1 extension per piston cell per tick", which is the cell-level busy rule
  above.
