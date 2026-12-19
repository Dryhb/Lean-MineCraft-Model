# Lessons from the MC26.3 models (Core_slimestone → Core_extended → Core_entities → Core_tnt)

Written 2026-12-07 for whoever builds the same models for another game version (1.12, 1.8, a newer 26.x).
Tags: [P'] = checked here (test, oracle or code reading with refs), [H] = belief, not checked.

## 1. Workflow that worked
1. `python3 ai/engines/tools/new_model.py MCx.y <Model> --from <parent>`: copies C + Java map, runs javarefs.
2. Read the Java of every new block/entity FIRST and write a spec with `[Class:lines]` refs (SPEC*.md). A read-only
   spec agent in parallel with an implementation agent saved a lot of time.
3. Change the C. Strip the `@ref/@java` annotation comments before scripted exact-match edits, re-annotate after
   (`javarefs.py --annotate`), never edit annotations by hand.
4. Gates, in this order, after every change:
   - REBUILD first (`c/build.sh`): a stale binary once made 43/46 cases "differ" for nothing.
   - Old behaviour byte-identical to the parent: 46 traces of ai/testing/cases (`umcases start trigger 150`),
     umshapes / umpinhole index ranges (`J lo hi`) compared with `cmp`.
   - Scenario tests (`tests/run_tests.py`), expectations derived from the Java and citing it.
   - Mutation check: break 2-3 lines on purpose, the matching tests must fail (proves the tests are not vacuous).
   - Oracle checks (section 3), `javarefs.py` 0 unmapped / 0 errors, `make_engines_page.py`.
5. Keep a RESUME.md in the model folder when work stops midway (state, decided scope, todo). It made a resume
   after a usage limit trivial.

## 2. Sources
- ai/src is a SUBSET of the decompiled game (blocks, world, ticks). Entities, phys/shapes, Mth, SectionPos,
  Cursor3D, ClassInstanceMultiMap, RandomSource had to be added. Use the SAME vineflower jar and copy only NEW
  files (`cp --update=none`): a fresh run differs in import style and can shift line numbers of files already cited.
  Record every addition in ai/notes/SOURCES.txt.
- Decompiling the whole client jar takes ~30 s; vineflower ignored `--included-classes` / `--thread-count`
  given as `--x=y`: extract the wanted .class files with unzip and decompile that folder with `-e=<jar>` instead.
- 26.3 classes are Java 25 (class version 69); the system Java was 21. The Prism launcher ships Java 25 runtimes,
  one with `javac` (`java-runtime-epsilon`). Classpath = libraries listed in Prism's `meta/net.minecraft/<ver>.json`.
  Older versions need older Java (1.12/1.8: Java 8) and their own launcher runtimes.

## 3. The Java oracle is the key tool [P']
- `Bootstrap.bootStrap()` works headless in ~4 s: real block states, real shapes, pure maths.
- Pure checks (no level): collision shapes of every state (DumpShapes), Shapes/VoxelShape collide queries
  (CollideCheck, >650k queries, 0 mismatches), Mth tables.
- Entity checks need a level. Old minecarts only tick on a `ServerLevel`, so EntSim builds a FAKE ServerLevel.
  Needed: block TAGS bound from the jar's `data/minecraft/tags` (else `#rails`, `#walls` are empty and Java silently
  behaves differently: an earlier run "passed" with empty tags), item components bound, a stub server object,
  emulated entity-section order. Its setBlock stores the state without updates, so block-side reactions to entities
  (detector rail un-pressing, landed sand placement, TNT/leaves/coral) are covered only by hand tests [H].
- Compare doubles as raw bits (hex). Same random seeds on both sides, thousands of random scenarios.

## 4. Engine-encoding lessons
- Drivers only used the BS macros/constructors, so the packed block-state layout could be widened safely
  (type 5 bits, extra 9-bit field for note/wall/rail/slab data).
- Update-queue entries had to carry more: the neighbour STATE for shape updates (walls, fence gates read it) and a
  FullNeighborUpdate kind with stored state + movedByPiston (rails). Shrinking the `limit` field to 9 bits broke
  old traces: keep field widths of the parent unless proved safe. Cost of 16-byte entries: ~8-10 % speed.
- Pass `movedByPiston` through onPlace / affectNeighborsAfterRemoval / removeBlock from the start: rails read it.
- Entities cost ~0 when none exist (Core_entities / Core_tnt run old workloads at parent speed).

## 5. Branches that were "unreachable" become reachable
Audit the parent's assumption list for every new block (see each model README). Here:
FullNeighborUpdate (rails), hasAnalogOutputSignal (detector rail; no-op without comparators), neighbour state in
shape updates, collision shapes read by blocks (walls, rail support), the moving piston's progress-dependent
collision shape (reading it calls getBlockEntity, with its side effect), falling blocks (first OOS, then entities),
piston toDestroy (first live with leaves = POPPED), entities in repeat detection.

## 6. Block facts to RE-READ per version (never assume)
- Push reactions in 26.3: anvil IMMOVEABLE, obsidian IMMOVEABLE (and a conductor), oak leaves POPPED (DESTROY),
  dead coral fan PUSH_PULL (pops only on support loss), rails/slab/gate/wall PUSH_PULL. Older versions differ.
- `Properties.ofLegacyCopy` copies instrument and push reaction (walls, slabs inherit from their base block).
- Conductor default = collision shape is a full block (sand, double slab yes; leaves, TNT no).
- Rails: noCollision; support = RIGID face (2-pixel ring) of the block below; leaves have an EMPTY support shape.
- Signal sources by BLOCK default state matter (RailBlock.updateState): redstone block, observer, detector rail.
- Shapes.rotate*: rotateHorizontalAxis = {Z: shape, X: rotate Y_90}; base orientation NORTH.

## 7. Physics exactness
- Collision is GRID-exact (VoxelShape.collideX scans the shape's own grid), not box-exact: an entity overlapping a
  block gets different answers. Port Shapes/VoxelShape/mergers/AABB literally; dump block shapes from the game.
- BlockCollisions: cells on the box faces count only for states with `hasLargeCollisionShape` (taller than 1 block:
  fence gate, wall, long piston head, moving piston): export the flag per state from the oracle.
- Compile with `-ffp-contract=off`; keep Java's float vs double constants and operation order (`0.98F` is a float).
- Trig in minecart code uses Mth's TABLES: dump them from the JVM (mthtables.h), never recompute with libm.

## 8. Entities
- Tick placement (26.3): blockTicks → blockEvents → ENTITIES → blockEntities. EntityTickList iterates a snapshot:
  entities added during the entity phase wait a tick; ones added earlier in the tick (sand starting to fall in the
  block-tick phase) tick the same tick.
- Entity query order = entity-section order (signed-long section key: negative coordinates sort after positive),
  then insertion order. Shapes.collide results depend on it.
- `minecart_improvements` feature flag selects OldMinecartBehavior vs NewMinecartBehavior: check per version.
- Worlds with no player and no forceloaded chunk stop ticking entities/BEs after 300 ticks: models assume "always
  ticking" [H].

## 9. Randomness
- Level.random is a LegacyRandomSource (java.util.Random LCG) in 26.3. Hidden draws advance it without visible
  effect: piston / gate / trapdoor sounds, note blocks, honey effects, popResource (3 nextDouble BEFORE the
  doTileDrops check), loot tables use their own sequence (unknown draw count).
- Decisions used: unseeded/clock-seeded rolls → OOS 253 (anvil damage roll, hopper minecart with ≥ 2 sources);
  TNT ignition kick → 0 [H] (user choice); TNT explosion → OOS 253. Exact RNG emulation is possible but costly.

## 10. Emergent mechanics
- TNT duplication came out of the exact transcription with no special case [P' smoke test]: during moveBlocks the
  moving-piston placement sends shape updates, a coral fan loses support and breaks, its neighbour update primes a
  powered TNT that the push already captured, so the TNT is both primed and moved.

## 11. Tooling pitfalls
- Hand-typed Java line ranges were off by a few lines 6 times out of ~80: print the first line of each range.
- javarefs anchors (`at` … `until`) silently grow when code is inserted between them; compare each ref's span length
  with the parent after edits. Function extents must be found by brace counting.
- 5 of the 17 shape tables in ai/testing/bruteforce/shape_tables are rejected ("bad table") by every engine
  including the locked one: stale format, regenerate or delete.

## 12. Porting checklist (new game version)
1. Decompile that version (same tool), build its oracle classpath + matching Java runtime.
2. new_model from the closest model; give anchors the version's lines in `"show"`; mark missing code `{"none": why}`.
3. Re-read sections 6, 8, 9 items in that version's code (push reactions, tick phase order, update order, entity
   order, RNG, feature flags). 1.12/1.8 differ a lot (no observer in 1.8, different update order and piston code).
4. Dump shapes and tables from that version's jar; rerun vox/ent oracle checks; port the scenario tests with
   re-derived expectations.

## 13. 1.12 (MC1.12/Core_tnt, 2026-12-07)
- A FULL-WORLD oracle beats hand tests: `oracle/WSim.java` subclasses the real WorldServer (Unsafe-allocated DedicatedServer +
  PlayerList, own empty IChunkGenerator, no chunk saving) and runs the vanilla tick phases. Block AND entity behaviour is compared
  bit-exactly tick by tick on thousands of random worlds; this caught signed zeros (addVelocity adds 0.0) on the first entity run.
- The 1.12 jar is obfuscated: remap it to MCP names with a small own ASM remapper (JDK internal ASM, hierarchy-aware lookups) and
  the public MCP srg + stable csv. The permission classifier refused running a downloaded remapper jar: write the tool instead.
- `Bootstrap.register()` redirects System.out: save and restore it. Java 8 runtime: Prism `jre-legacy`; compile with javac 21
  `-source 8 -target 8` (not `--release 8`: sun.misc.Unsafe needed).
- The oracle must load chunks >= 32 blocks around entities (updateEntityWithOptionalForce skips entities near unloaded chunks), and
  dumping must not call World.getTileEntity (it purges invalid TEs / creates TEs): read the chunk TE map.
- Random generators: plain random cubes rarely build long rail lines; mutations survived them. Add structured generators (floors,
  lines) and targeted scenarios, and always run a mutation check per feature.
- A carpet source is fine for reading if every carpet hook is checked at its default (list them in SPEC.md).

## 14. 1.15 (MC1.15/Core_tnt, 2026-12-11)
- Port the GEOMETRY layer first and check it alone: four leftover 26.3 details in umvox.h (forAllBoxes order in `optimize`,
  `IndirectMerger`, `findBits`, `Shapes.create`) passed thousands of block runs but made entities stop at different grid points.
  `vox_check.sh` found all of them in one run (420 -> 0 lines); run it before chasing entity diffs.
- A shape's grid (its coordinate list) is behaviour, not representation: `collide` returns at the first full cell past the
  box, so an extra grid point (e.g. 1/8 steps from a CubeVoxelShape merge) changes where an entity stops.
- Empty-looking stream members matter: 1.15 puts the world-border shape into the entity collision list; inside the border it
  never blocks but still turns |d| < 1e-7 into 0.
- Entity order: in 1.15 an entity changes chunk list only in `updateChunkPos` after its own tick (26.3: on every position
  change), and queries walk chunk x then chunk z, both signed (26.3: section key, z unsigned).
- Random generators miss rare mechanics: 4 of 6 mutation checks survived 100 random ENTS runs and were only caught by the
  scenario that first exposed each bug. Keep those scenarios (seed:index) as regression tests.
- Scenario start files must name every property (`extended=0`, `sticky=0`, `powered=0`): the oracle fills defaults, the C
  driver refuses, and run_scenarios.py then reports "run count C 0".
- Keep oracle batches small and niced (`nice -n 19`, one JVM, <= 200 runs): the user's PC lags otherwise.

## 15. Beta 1.7.3 (MCB1.7.3/Core_rails, 2026-12-19)
- **No server jar**: Beta singleplayer ran `World` inside the client. Use the client jar remapped to MCP names (RetroMCP b1.7 mappings, `Remap.java`);
  the headless oracle needs only a `World` subclass with a stub `ISaveHandler` and an in-memory `IChunkProvider` (chunks `new Chunk(w, new byte[32768], x, z)`);
  Block / Item static init works without LWJGL. The folder is `MCB1.7.3`, `model.json` version `"b1.7.3"` (`make_engines_page.py` compares case-insensitively and sorts
  betas below releases); `javarefs.py` takes `_src` = `ai/Other_MC_version/src_b173` (class names are unique under `net/minecraft`).
- Tick order is the **client's**: `updateEntities()` before `tick()` (entities and tile entities first, then scheduled ticks). There is no block-event queue:
  `playNoteAt` runs `Block.playBlock` immediately, so pistons move inside `onNeighborBlockChange` (use the per-Block-instance `field_31048_b` flag exactly).
- `Chunk.setBlockID` keeps the old metadata during `onBlockRemoval` and runs `onBlockAdded` with the local id even if a nested change replaced the cell: a rail written
  over a lever whose removal pops it ends in a Java `NullPointerException` (`RailLogic.<init>`): report 253, and let the checker require the match.
- The decompile loses some synthetic helpers (`BlockRail.isPoweredBlockRail`, `this.rail`): read the stack trace (`WSIM_TRACE=1`) and the bytecode semantics, not the
  decompiled call. Method names are partly unmapped (`func_31043_h`, `field_31048_b`): keep the MCP-style names in comments.
- The tool-output compressor elides repeated text: when comparing traces use `cmp` / md5 and small python summaries, never eyeball long diffs.
- Beta minecarts: no speed cap, `MathHelper.sqrt_double` returns a float, cart-cart push uses `prevPosX` by mistake, furnace fuel draws `Entity.rand` (seed it in both
  oracle and C: the 48-bit LCG is 5 lines). 125-cell sponge notification means pistons 3 blocks away update.
- Java 8 `Math.atan2` is fdlibm (`StrictMath`), not libm: port e_atan2.c / s_atan.c and test it alone against the JVM on ~400k inputs (special
  values too). Swapping in libm `atan2` gave no difference in 300 oracle runs, so only the direct test proves the port.
- Boats without water still have real behaviour (gravity, break rule, yaw steps, solid box). A mutation that removes one of two identical box
  additions cannot be detected: check that a mutation changes semantics before counting it as a "survivor".
- Workflow that worked: oracle first, smoke trace, then the C engine in one pass from the source with `@ref` comments; the random generators found every bug
  within the first 100 scenarios; add a `lines` generator (long rail lines with powered rails, slopes and obstacles) for entity code.
