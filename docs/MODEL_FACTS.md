# Model validation facts — things every redstoner knows, to prove in the Lean model

Goal: if the model proves the behaviour we know from playing (vanilla Java 26.3), we trust it much more.
Each item is a small, concrete Lean theorem, usually on a tiny world built with `St.ofList`: run `serverTick`
a few times, then look at the world. Most can be closed by computation (`decide` or `rfl` on a concrete run).
Some need a general statement ("for every world where ..."), marked **(G)**.
Check each fact against the game before proving it. If a proof fails, either the model or our memory is wrong:
both outcomes are useful. "gt" = game tick.

## A. Piston extension and retraction
1. A powered piston with air in front extends: after its tick the base is `extended=true` and the head is in front.
2. Extension timing: the pushed block is a moving block for ticks t and t+1, and is a normal block again at the end of tick t+2.
3. A piston pushes a line of 12 blocks; with 13 in a row it does not extend at all. **(G)**
4. A piston never pushes itself, and never pushes another extended piston, a piston head or a moving block. **(G)**
5. A retracted piston can be pushed by another piston; an extended one cannot.
6. A non-sticky piston retracting leaves the pushed block where it is.
7. A sticky piston retracting pulls back the block in front of its head (if pullable).
8. A sticky piston given a 1-gt pulse "spits" its block: the block stays at the extended position (0-tick drop).
9. A piston powered from its front face only does not extend (the facing side is not an input). **(G)**
10. A piston extending into a moving block fails (moving blocks are immovable).
11. A piston whose head is removed loses its head: the base becomes a retracted piston after the update, or breaks (check the game).
12. Retraction timing: after the retract event the base is a moving block for 2 ticks and lands as a retracted piston.

## B. Quasi-connectivity and updates
13. QC: a redstone block two above a piston, with the piston receiving a block update, makes it extend.
14. BUD: a QC-powered piston that receives no update stays retracted.
15. A redstone block placed next to a piston (setBlock with flags 3) updates it, so it extends that tick.
16. Removing the power source next to an extended piston makes it retract on the update.
17. Shape updates alone (flags 2, e.g. an observer toggling) do not trigger a piston's neighbour check. Check this in the game.
18. Neighbour-update order is W, E, D, U, N, S; shape-update order is W, E, N, S, D, U. Show one observable consequence.

## C. Power sources and conductors
19. A redstone block powers all 6 adjacent pistons, but not through a solid block (no strong power). **(G)**
20. A powered observer strongly powers the block behind it, which then powers pistons next to that block.
21. Glass, pistons, observers, redstone blocks and honey are not conductors; sandstone, slime, note blocks and lamps are. **(G)**
22. A pushed redstone block powers pistons at its new position after it lands, but not while it is still moving.
23. An iron trapdoor is not a power source and not a conductor. **(G)**

## D. Observers
24. An observer fires 2 gt after a change in front of it, and its output stays on for 2 gt.
25. An observer only reacts to changes of the block it faces, not to changes beside or behind it.
26. An observer reacts to any change of the watched block's state (e.g. a lamp turning on), not just block placement.
27. Two observers facing each other form a clock: the state is periodic and never stops.
28. An observer that is moved by a piston fires when it lands. Check the exact rule in `ObserverBlock.onPlace`.
29. An observer facing a piston fires when that piston extends (the base state changes).

## E. Lamps, note blocks, trapdoors
30. A redstone lamp turns on in the same tick it is powered.
31. An unpowered lamp turns off 4 gt (2 redstone ticks) after losing power.
32. A note block plays once on a rising edge (a block event), not every tick while powered.
33. A note block's instrument depends on the block below it (sandstone gives basedrum, glass gives hat).
34. A note block with a non-air block above it does not play (except mob heads).
35. An iron trapdoor opens when powered and closes when unpowered, in the same tick as the update.

## F. Slime and honey
36. A slime block glued to a pushed block moves with it, and drags its other pushable neighbours.
37. Slime and honey do not stick to each other. **(G)**
38. Glazed terracotta is pushed, but is not pulled by a sticky piston and is not dragged by slime.
39. The 12-block limit counts every block of the slime structure. **(G)**
40. A sticky piston pulling a slime block pulls the whole attached structure.
41. A slime structure touching an immovable block (an extended piston) makes the whole push fail.

## G. Flying machines and global properties
42. The classic 2-piston observer flying machine moves 1 block per period, and the period equals the value measured in game.
43. A machine with no power source never extends any piston (`NonPistonK`-style). **(G)**
44. Blocks are never created: the number of slime blocks, and of real blocks, never increases. **(G)**
45. Translation invariance when at most one cell is vacated per push: the same machine shifted by v behaves shifted by v. **(G)**
46. The HashMap order matters: give one slime structure whose vacated cells are updated in an order that depends on position.
47. A 0-tick (extend and retract in the same tick) leaves the pushed block placed instantly (`finalTickPlace` logged).
48. Two pistons pushing into the same cell in the same tick: the first event in the queue wins, and the second fails.
49. A flying machine cannot move faster than 80/13 b/s, as a sanity link to `speed_bound`: it should contradict a fake faster trace.
50. Every machine in `testing/cases` matches its end schematic in the Lean model (already checked numerically; prove a couple with `decide`).

## How to start
- Write a helper `runTicks k (St.ofList world)` and prove each concrete fact with `decide`, or `by native_decide` only with
  the user's approval, since it adds an axis of trust. Use explicit small worlds.
- **(G)** items reuse existing lemmas: `resolve_facts`, `pullOne`, `pushRay`, `Quiet`/`SQ.all`, and the invariants
  `InvSlimeA`/`InvSlimeB`.
- Facts marked "check in the game" have to be confirmed against the game before proving them.

## Status (2026-11-28): all 50 attacked, all in `lean/UM/ModelFacts.lean` (builds, no sorry, standard axioms)
Concrete facts are kernel-checked runs (`decide +kernel`, no native code). Whole file: ~1 min.
- **Proved as stated:** 1-8, 10 (G), 11 (the base breaks), 12-35, 37 (G), 38, 40, 46-50; 3 and 4 also in (G) form
  (from `resolve_facts`), 21 and 23 (G).
- **Statement was wrong, corrected version proved:**
  - 36: a pushed *non-sticky* block does not drag a slime beside it. Only sticky blocks in the structure branch.
  - 41: an immovable block *beside* a slime structure is left behind. Only one *in front of* a block of the
    structure makes the push fail.
- **Proved only on concrete worlds; the (G) form is not proved (hard, > 100 lines):**
  - 9, 19, 39.
  - 43 needs a whole-engine invariant "no redstone block / observer", like InvSlimeA (~600 lines).
  - 44 is proved in (G) only for slime/honey (a slime-free state stays slime-free); the "count never grows" form is open.
  - 45 is concrete (the flying machine at an offset); the general form needs a HashMap-order hypothesis.
  - 27: periodicity checked over 3 periods only, not "forever".
- **Model values to confirm in game:**
  - 27: the observer clock has period 6 gt (A on 2, B on 2, both off 2). Powered observers ignore changes.
  - 17: shape updates do not trigger pistons.
  - 28: a moved observer fires 2 gt after landing.
- **Finding (42):** the classic 2-sticky-piston flying machine (cases/10gt_e, 1 block per 10 gt) makes one 0-tick
  placement per period: the slime pushed by the west piston is placed by `finalTickPlace`. So it is *outside* the
  scope of `speed_bound` (no 0-tick). A version of the theorem that allows this kind of 0-tick is needed to cover it.
