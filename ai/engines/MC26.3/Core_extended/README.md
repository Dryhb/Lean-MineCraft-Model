# MC26.3 / Core_extended

Core_slimestone + **sand, anvil, oak slab, oak fence gate, cobblestone wall, rail, powered rail, activator rail,
detector rail** (one representative per family). Started 2026-12-06 from `MC26.3/Core_slimestone`
(`ai/engines/tools/new_model.py`). Status: **in progress, untrusted** — there is no Lean model of the new blocks.

## Layout
- `c/engine/umengine.h`: the engine. New sections: *Shapes* (collision / support boxes, face slices, FULL / RIGID
  sturdiness), *Walls*, *Rails* (RailState, power search, detector rail); new cases in updateShape, onPlace,
  affectRemoval, neighborChanged, blockTick; FullNeighborUpdate in the update queue.
- `c/drv_cases.c` parses the new blocks (`sand`, `anvil facing=`, `oak_slab type=`, `oak_fence_gate facing= open= powered= in_wall=`,
  `cobblestone_wall up= north= east= south= west=` (none/low/tall), `rail shape=`, `powered_rail|activator_rail|detector_rail shape= powered=`).
- `tests/run_tests.py` + `tests/tests.json`: 18 scenario tests (expectations derived by hand from the Java, each cites its method).
- `java_refs_map.json`: Lean refs (inherited) + `_java` (direct Java refs of the new code) + `_c_only` (helpers, [H]).

## Behaviour of the new blocks (Java 26.3)
| block | piston | updates |
|---|---|---|
| sand | PUSH_PULL, conductor (full cube), instrument SNARE | onPlace / any shape update: tick in 2 gt; tick with AIR below -> falls = entity -> **run stops, out of scope (253)** |
| anvil | **IMMOVEABLE** | same falling rule; damage only happens when it lands (never reached) |
| oak slab | PUSH_PULL; only the double slab is a conductor; BASS | none (waterlogging excluded) |
| oak fence gate | PUSH_PULL, BASS | neighborChanged: signal -> open = powered (flags 2); updateShape: in_wall from walls on its side axis (reads the queued neighbour state) |
| cobblestone wall | PUSH_PULL, BASEDRUM | updateShape: side connection (wall / sturdy face / fence gate across), low/tall from the DOWN face of the block above, post rule |
| rails (4) | PUSH_PULL, no collision | onPlace: RailState.place (reconnects neighbours, writes them from their stale RailState); straight rails then queue a FullNeighborUpdate with movedByPiston; neighborChanged: pop without RIGID support below (or slope side), else rail: re-place on a signal source with 3 potential neighbours, powered/activator: 8-rail power search; removal: neighbour updates unless moved by a piston |
| detector rail | — | signal 15 when powered (direct only UP); no minecarts: a powered one unpowers on place / tick and notifies its connections |

## Audit of the parent model's assumptions (ai/notes/ASSUMPTIONS.txt) with the new blocks
| item | status in Core_extended |
|---|---|
| L1 hash order, L2 world Z^3 / box | unchanged |
| P1-P5 | unchanged (P5: AIR is still the only air block) |
| C1-C4 | unchanged |
| C5 no fluids | still holds: waterlogged = false everywhere, so every water-tick branch (slab, wall, rail, gate) is dead |
| E1 block set | extended by the 9 blocks above; the dynamics only writes blocks of the set (rail pops write AIR) — except a falling block, which is DETECTED (253) |
| E2 no entities | **now reachable**: falling sand / anvil -> DETECTED (253). Items of popped rails: ignored (no item can change a block of the set) [H]. Minecarts: absent, so a detector rail is never pressed |
| E3, E4 | unchanged (fence-gate sounds and game events have no listener: no sculk) |
| E5 FullNeighborUpdate unreachable | **now FALSE**: rails call Level.neighborChanged(state, ...) -> implemented (queue kind U_FULL, stores the state and movedByPiston) |
| E5 hasAnalogOutputSignal false | **now FALSE** for the detector rail: Level.updateNeighbourForOutputSignal runs but only reaches comparators: none in the set -> no effect |
| E5 no POPPED block | still holds: every new block is PUSH_PULL except the anvil (IMMOVEABLE); toDestroy stays empty |
| C engine: "updateShape ignores the neighbour state" (ShapeUpdate's neighborState not stored) | **now FALSE**: walls and fence gates read it -> stored in the queue entry |
| C engine: movedByPiston not passed to onPlace / affectNeighborsAfterRemoval / neighborChanged | **now FALSE**: rails read it -> passed (removeBlock uses flags 3 \| 64 when moved) |
| C engine: collision shapes never read | **now FALSE**: walls (face of the block above, sturdy side faces) and rails (RIGID support) read them, including a moving piston's shape (offset by its progress; reading it calls getBlockEntity, with the same side effect as Java) |
| S3 note instruments | SNARE added (sand under a note block) |
| worksAboveNoteBlock false for the set's instruments | still holds |

New hypotheses [H] of this model: the face-slice rule (a box belongs to the face shape when it crosses the slice just
inside the face). The rotation sense of `Shapes.rotate*`, assumed here, was later confirmed from Shapes.java [Shapes:40-104]
and the exact VoxelShape port of Core_entities matches the game on all block states.

## Validation (2026-12-06)
- Regression vs Core_slimestone on old blocks: 46 saved cases with identical traces; umshapes 400k / umpinhole 300k
  indices byte-identical.
- 18/18 scenario tests (hand-derived expectations [H]); mutation check: 3 injected bugs each fail their tests.
- NOT done: comparison with the game (in-game tests of the scenarios would turn the [H] expectations into facts).
- Speed: ~18% slower than Core_slimestone on old-block workloads.

## Next
- In-game check of `tests/tests.json` scenarios (Prism instance); then brute-force support for the new blocks in umshapes.
