# Model validation, round 2: 50 harder facts (geometry, locality, conservation, symmetry)

Round 1 (MODEL_FACTS.md) checked single mechanics on tiny worlds. Each fact here is a general (G) theorem
(mostly "for every state ...") or a hard concrete one. A proof shows the model has properties every redstoner
relies on. A counterexample shows a model bug or a surprising game fact; both are worth recording.
Notation: event = one piston block event, d = piston facing, p = piston position, k = number of pushed blocks.

## A. Geometry of one push / pull
1. Slime-free push = a ray: a successful push moves exactly p+d, ..., p+kd (k ≤ 12), and p+(k+1)d is air.
2. The block behind a pushing piston (p−d) is never moved in direction d by that event.
3. The pushed set is connected: every pushed block is linked to p+d by a chain of pushed blocks, each adjacent
   to the next.
4. No overwrite: every destination cell is either the source of another pushed block or air.
5. Every moved block moves exactly one cell, in the push direction (± d), never sideways.
6. Slime-free pull moves ≤ 1 block, namely p+2d (`pullOne`, already proved: restate on the tick level).
7. A pull never moves a block that is not glued (via a chain of sticky contacts) to p+2d.
8. Front-face monotonicity: the pushed set only grows when blocks are added in front of the structure.
9. An immovable block at p+d means the event changes no cell at all.
10. The piston base never changes position because of its own event.

## B. Locality and "speed of light"
11. One block event changes only cells within L∞ distance 13 of the piston.
12. Per tick, a cell can change only if it is within distance 14 of a piston that had an event, an observer
    that ticked, a lamp, a note block or a trapdoor that was updated (the cell itself).
13. Light cone: after k ticks, the state outside the 14k-neighbourhood of the initial non-air cells is unchanged.
14. Neighbour-update bound: one `setBlock` with flags 3 delivers exactly 6 neighbour updates and 6 shape updates.
15. A cell receives at most 6 · (number of changed neighbours) neighbour updates per tick, plus 1 per observer
    output facing it.
16. Neighbour-update cascades are finite and their length is bounded by a function of the number of non-air cells
    (no infinite update loop in one tick).
17. `pistonSignal p` depends only on cells within L1 distance 3 of p (QC cone: neighbours of p and of p+up,
    and their conductor neighbours).
18. An observer's scheduled tick depends only on its front cell: changes elsewhere never schedule it (G form of
    fact 25).

## C. Conservation and counts
19. Without head removal, the number of real blocks (counting moving blocks as their carried block) is
    constant across a tick.
20. The number of pistons (base, extended or retracted, or carried) is constant across a tick, unless a head is
    destroyed.
21. A push of k blocks creates exactly k+1 block entities (k blocks + head). A retraction creates 1, or 2 if it
    pulls a block.
22. Every moving block entity lands after exactly 2 of its own ticks (progress 0, 1, 2), unless it is
    `finalTick`ed earlier.
23. Without 0-ticks, a given block moves at most once every 3 game ticks (the base of Myren's "3").
24. With 0-ticks, a block can move twice in one tick. Give an explicit world, the classic 0-tick chain.
25. Observers never change facing; glazed terracotta keeps its facing when moved.
26. Moved blocks keep their full state (a lit lamp stays lit; a powered observer stays powered) until their own
    update logic runs after landing.
27. An extended piston in a quiet state (no pending events, no moving blocks) always has a matching head at p+d.
    Otherwise give a counterexample: a "headless piston".
28. A trapdoor's `open` equals its `powered` after every update (no player interaction).

## D. Power
29. Signals are 0 or 15 only (no signal-strength gradients in this block set).
30. Strong power (directSignal) comes only from powered observers, through their back face.
31. Monotonicity: adding a redstone block never makes a powered piston unpowered.
32. Fact 9 in (G) form: changing the cell in front of a piston, between two non-observer states, does not change
    `pistonSignal`.
33. Lamp steady state: in a state with no pending ticks, a lamp is lit iff `hasNeighborSignal` holds.
34. A world with no redstone block and no observer never extends a piston (G form of fact 43).
35. A world with no observer and no pending tick is static after one tick if no piston event is pending.

## E. Symmetry
36. Translation invariance of the resolver: resolve(shift v s, p+v) = shift v (resolve(s, p)), exactly.
37. Translation invariance of one tick whenever every push of the tick vacates at most one cell (the HashMap
    order is irrelevant). G form of fact 45.
38. Rotation invariance of the resolver up to order: the SET of pushed blocks commutes with rotations of the world.
39. Mirror asymmetry: give a world whose east-west mirror image behaves differently (because of the W,E update
    order), and show that the difference is only in event order.
40. The HashMap order depends only on the positions mod 2^16 in each coordinate (with the hash formula), so the
    whole tick is invariant under shifts by multiples of that period.

## F. Engine sanity
41. Determinism and fuel: if the run with fuel n has no out-of-scope flag, every n' ≥ n gives the same state
    (justifies `Step` = "some fuel suffices").
42. Event dedupe: two identical block events queued in one tick run once.
43. Events queued during the event phase run in the same tick: a chain of two pistons where the first push
    powers the second gives both events in one tick, in queue order.
44. Due scheduled ticks run in sub-tick order (FIFO for equal trigger time and priority).
45. Treeified HashMap bins never occur for ≤ 12 distinct keys (`hmCapacity ≠ none`), or give a 12-block structure
    that hits the "hashmap treeify" out-of-scope case.
46. `Obs.shift` is a group action: shift v ∘ shift w = shift (v+w), and shift 0 = id.

## G. Flying machines
47. A flying machine's displacement v is parallel to some piston's axis (no diagonal flying machine with a single
    axis of pistons; give the exact statement or a counterexample).
48. Every flying machine contains a sticky element (a sticky piston, or slime or honey); otherwise nothing ever
    pulls a pusher back.
49. Every flying machine contains an observer (the only self-retriggering source in this block set).
50. 0-tick version of the speed bound: prove 13|v| ≤ 4T for machines whose 0-ticks are only "late retractions"
    (a `finalTickPlace` of a block already at its destination), which covers the classic machine (round-1 fact 42).

## Status (2026-11-28): all 50 attacked, results in `lean/UM/ModelFacts2.lean` (builds in ~10 s, no sorry, standard axioms)
- **Proved in (G) form, 16:**
  - Pushes: 1 (ray + air after), 2, 4, 6, 9 (resolver refuses and `moveBlocks` leaves the state unchanged), 10.
  - Updates and power: 14 (definition level), 17, 18, 22 (one BE tick: progress +1, no cell changed), 29, 30,
    32 (G form of round-1 fact 9).
  - Engine sanity: 42, 46 (composition and zero).
  - 36: the resolver commutes with translation, with exact order and flag. It needed ~165 lines, over the
    100-line budget, but it is done.
  - 2 is proved *with* slime allowed. The block behind a pusher would have to move into the piston cell, and the
    resolver never does that (hypothesis: the piston cell is not air).
- **False as stated, 1:**
  - 31: replacing a powered observer with a redstone block unpowers a piston fed through sandstone. A redstone block
    gives no strong power. Counterexample `g31_not_monotone`.
- **Corrected, 1:**
  - 40: the HashMap period is not 2^16. A shift by 2^16 changes buckets, while 2^22 keeps them on 210 sample cells.
    The bit-level general proof was not attempted.
- **Concrete (kernel-checked runs), 7:**
  - 21: a push of k blocks makes k+1 block entities; a retraction makes 1, or 2 with a pull.
  - 24 + 43: a block moves twice in one tick through a 0-tick chain, with 3 chained events in that tick.
  - 25: facing is kept when moved.
  - 26: a lit lamp lands lit and turns off 4 gt later. A powered observer is reset on landing and does *not* fire.
  - 39: a mirror-symmetric world gives an asymmetric result (W updated before E).
  - 44: due ticks run in sub-tick order.
- **Not proved, 25, with reasons:**
  - **Need a whole-engine invariant** (each about the size of InvSlimeA, ~600 lines): 19, 20, 28, 34, 48, 49 (both
    build on 34), 35, 33.
  - **Engine-level locality:** 11, 12, 13. The slime-free resolver-level part of 11 follows from 1.
  - **Engine-wide induction with a non-state relation:** 41 (fuel monotonicity), 37 (36 lifted to every engine
    function, plus the HashMap order).
  - **Resolver internals:** 3 and 7 (connectivity through sticky chains), 38 (the branch order follows
    `Dir.values`, so only the set is invariant).
  - **Myren accounting:** 23 is used inside `speed_bound` (weights 3 − progress) but not stated on its own.
  - **Ill-posed as written:** 8, 15, 16.
  - **Open (need a search or new research):** 5 at the engine level (true by the code: dest := pos.rel pushDir),
    27 (headless pistons), 45 (my estimate: 9 colliding keys need ≥ 5 connectors in a 12-block connected set, so
    likely impossible near the origin), 47 (probably false: there are diagonal 2-axis machines), 50 (0-tick-tolerant
    speed bound).
