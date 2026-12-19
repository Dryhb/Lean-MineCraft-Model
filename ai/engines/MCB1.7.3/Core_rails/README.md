# MCB1.7.3 / Core_rails

C engine for **Minecraft Beta 1.7.3** (started and completed 2026-12-19): pistons, sticky pistons, rails, powered rails, detector rails,
minecarts (empty, chest, furnace), fences, glass, soul sand, sponge, trapdoors, stone slabs, wooden stairs, glowstone, stone, and a lever as the
only power source. Status: working: bit-exact against the real Beta 1.7.3 code on generated scenarios (headless `World`, not a live client). [P']

Source and ground truth:
- Beta had **no server jar**: singleplayer ran the whole `World` inside the client. Source = the client jar `ai/Other_MC_version/client_b1_7_3.jar`
  (sha1 43db9b49...), remapped to MCP names (RetroMCP b1.7 mappings) as `mcp_map_b173/client_mcp.jar`, decompiled to
  `ai/Other_MC_version/src_b173/net/minecraft/src` (git-ignored). Every `[Class:lines]` ref is checked there (`javarefs.py`: 0 unmapped, 0 unresolved).
- Ground truth: the real classes run headless by `oracle/WSim.java` (a `World` subclass with an in-memory chunk provider). See `oracle/README_oracle.md`.

## Blocks (19 ids)
air, stone (1), sponge (19), glass (20), powered_rail (27), detector_rail (28), sticky_piston (29), piston (33), piston_head (34),
piston_extension (36, only produced by pistons), double_stone_slab (43), stone_slab (44, meta 0 = stone), wooden_stairs (53), rail (66), lever (69),
fence (85), soul_sand (88), glowstone (89), trapdoor (96). Metadata uses the Beta 4-bit values (`meta=N`).
Entities: `minecart`, `chest_minecart`, `furnace_minecart` (`EntityMinecart` types 0, 1, 2), `boat` (`EntityBoat`, on land: there is no water in the model).
**Not in Beta 1.7.3**: the **activator rail** (added in 1.5): dropped. The **lever** is an addition to the requested list: the only way to get power
(no redstone dust / torches / blocks in the set); it is the `pulse` trigger block.

## Input syntax (same trace format as `MC1.8/Core_tnt`)
`umcases start.txt trigger.txt maxTicks` (`sh c/build.sh` builds `c/umcases`).
- start.txt: `x y z <block> [meta=N]` (placed silently, no updates, first line wins; `piston_extension` cannot be placed) and
  `entity <minecart|chest_minecart|furnace_minecart|boat> x y z mx my mz [fuel=N pushx=D pushz=D seed=N]` (boat: `seed=` only). Keep `y` within 1..126.
- trigger.txt (run before the tick-0 dump): `poke x y z <block> [meta=N]` (`setBlockAndMetadataWithNotify`), `pulse x y z [meta=N]` (a **lever** with bit 8
  set, default `meta=5`, removed with `setBlockWithNotify(0)` after tick 1: the Beta short pulse), `use x y z` (`blockActivated`: lever / trapdoor),
  `update x y z` (`onNeighborBlockChange` from air), `noauto`.
- Trace per tick: `T t`; `B x y z name meta [| piston <stored> meta= dir= ext= head= prog=<float bits> last=<float bits> [noworld] [inv]]` (box = coordinates
  +-16, sorted y, z, x); `L` tile entities in `loadedTileEntityList` order; `K` scheduled ticks in set order; `E kind px py pz mx my mz` (doubles as raw hex
  bits) `onGround fallDistanceBits yaw=<rotationYaw float bits> <flip flag field_856_i> [| fuel= push=]`.

## Layout
- `c/engine/bengine.h`: block engine (world setters, recursive neighbour updates, power, scheduled ticks, tile entities, pistons, rails / `RailLogic`,
  other blocks, `clientTick`). `c/engine/bent.h`: AABB collision, `Entity.moveEntity`, minecart, piston entity push, entity phase, entity lines.
  `c/drv_cases.c`: driver. `java_refs_map.json` / `java_refs.json`: every C function linked to Java lines (89) or documented C-only (23).
- `tests/wsim_check.py` (`random|rails|carts|lines N SEED [ticks]`), `tests/run_scenarios.py` + `tests/scenarios/*` (8 named scenarios with expectations:
  `qc`, `short_pulse`, `rail_power_limit`, `detector_cart`, `furnace_push`, `double_slab`, `trapdoor_power`, `sponge_removal`).
- `SPEC.md`: code-reading notes with refs and the **1.8.9 vs b1.7.3** table.

## Validation (2026-12-19) [P']
Both sides print the same trace and the traces must be byte-identical; see `model.json` `validation` for the counts and the mutation checks.

## Out of scope (-> `ABORT 253`) and assumptions
- 253: `RailLogic` constructed on a cell that is no longer a rail (Java `NullPointerException`, e.g. a rail written over a lever whose removal pops it); tile entity
  access with `y` outside 0..127; a tile entity without world in `updateEntity`; update recursion deeper than 1500. 254: fixed box (96^3, margin 6) / capacity overflow.
- [H] Item drops are ignored (the oracle drops `EntityItem`s); `World.rand` is a zero source (nothing in the block set draws from it); minecart pitch is always 0
  (not traced); minecart `Entity.rand` is a per-cart seeded `java.util.Random` (`seed=`), exact LCG; no players,
  mobs, fluids, random block ticks, lighting; all chunks exist; entities always tick; no `y` below 0 / above 127 for blocks.
- Minecart yaw (2026-12-19) [P' oracle]: `rotationYaw` and the flip flag `field_856_i` follow [EntityMinecart:465-490] exactly (`prevRotationYaw`
  set in [World:1206], `setRotation` `% 360.0F`). `Math.atan2` in Java 8 is fdlibm `StrictMath.atan2`, ported as `jatan2` (bit-identical to Java 8 on
  400,196 inputs incl. special values). Yaw never feeds back into the cart physics (only riders, rendering and saving read it). Oracle: lines 300 (s101,
  80 gt) + carts 300 (s102, 60 gt), 0 differences with yaw and flip in the trace (2,366 distinct yaw values, flips set in ~27k entity lines); mutation
  "no +180 when flipped" is caught (carts s103).
- Boats (2026-12-19) [P' oracle]: `EntityBoat.onUpdate` [EntityBoat:128-318], singleplayer branch, no water, no rider: `Entity.onEntityUpdate`
  (`posY < -64` kills; not reachable in the 96^3 box), every water slice test is false so `motionY += 0.04F * -1` each tick, 0.4 cap, halving on
  ground, `moveEntity`, then the boat BREAKS when it collided horizontally and its horizontal speed AFTER the move is > 0.15 (so only a hit
  with speed left on the other axis breaks it, `tests/scenarios/boat_break`; planks / sticks ignored), else drag 0.99F / 0.95F; yaw moves toward
  the `atan2` of the move by at most 20 degrees per tick (no flip flag, unlike minecarts); boats push only boats (`Entity.applyEntityCollision`,
  0.05F, `abs_max` distance) and minecarts push only minecarts. Boats are solid to every moving entity (`getBoundingBox` = their box), detector
  rails ignore them (`getEntitiesWithinAABB(EntityMinecart.class)`), pistons move them. Splash-particle `Entity.rand` draws are replayed (values
  unused). Oracle: boats 200 (s201, 60 gt) + 400 (s203, 80 gt) floor scenarios with boats and minecarts: 0 differences (2 Java crashes matched by
  253; 493 boats in s201, 51 of them broken, 518 distinct yaw values); regression carts / lines / random / rails 200 each (s204-207): 0 differences.
  Mutations caught (boats 120, s202): yaw clamp 20 -> 21 (84 diffs), no break (31), boat push 0.05 -> 0.04 (38), detector sees boats (45).
- No power sources except the lever and the detector rail; no redstone dust, torches, repeaters, buttons, plates, TNT, sand.

## Main differences vs 1.8.9 (details: SPEC.md)
No block-event queue (pistons act inside the neighbour update, so a 1-tick pulse changes what is dropped); different tick order (entities, then block ticks);
linear 13-cell piston scan with raw moving-block writes, `func_31041_f` quasi-connectivity (y+2, sideways at y+1); no slime, no activator rail;
`Chunk.setBlockID` keeps old metadata during `onBlockRemoval`; sponge removal notifies 5x5x5 cells; minecart without speed cap, bugged cart-cart push; boats break only on a horizontal hit with > 0.15 speed left after the move.
