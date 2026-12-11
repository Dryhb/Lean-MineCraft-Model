# MC1.8 / Core_tnt oracle (real vanilla 1.8.9 code, headless)

## Build / run
- `./run.sh <Class> [args]` compiles with the Prism JDK 21 javac (`-source 8 -target 8`) and runs on the Prism `jre-legacy` (Java 8) under
  `systemd-run ... MemoryMax=6G MemorySwapMax=0`. Jar: `ai/Other_MC_version/mcp_map_1_8/server_mcp.jar` (= `server_1_8_9.jar` remapped with
  `mcp.srg`; `./run.sh --remap` rebuilds it with `Remap.java`). `log4j2-quiet.xml` is passed so the jar's broken log4j config does not print
  into stdout (the trace is stdout).
- `./run.sh WSim start.txt trigger.txt maxTicks` -> trace on stdout; `WSim --batch list.txt` (`start trigger ticks outfile` per line).
  Use absolute paths for the files (run.sh does `cd`).
- `./run.sh DumpBoxes > ../c/engine/boxes18.h`, `./run.sh DumpProps > out/props.txt`.
- Tests: `tests/wsim_check.py` (`cases`, `random N SEED [ticks]`, env `HEAVY FLOOR ENTS ENT`), `tests/run_scenarios.py`. `ORACLE_ONLY=1` runs
  the Java side alone (no C binary) and reports JAVA-ERROR traces plus sanity counters. Files go to `oracle/out/sc/`.

## Input / trace
Same syntax and trace (`T`, `B`, `L`, `K`, `E` lines) as the 1.12 oracle, with 1.8.9 block ids / properties (properties print alphabetically).
Rejected with a clear error (`JAVA-ERROR block observer does not exist in 1.8.9`): observer, cyan_glazed_terracotta, honey_block, coral,
any name that is not a 1.8.9 block, numeric ids. The trigger `fire` (observer) is rejected too. `update x y z` = `notifyBlockOfStateChange(p, air)`.
Entity lines unchanged (falling_block, tnt, minecart, chest_/hopper_/furnace_minecart); minecart `fuel` prints the private field, container
slots print `item*stackSize` (empty = null), TNT `fuse` is the public field.

## Changed from 1.12
- API: `IChunkProvider` + `ChunkProviderServer(world, NoLoader, EmptyGen)`, `IWorldAccess` listener, `ServerConfigurationManager`
  (private `serverConfigManager`, `viewDistance`) instead of PlayerList, `WorldSettings.GameType`, `spawnEntityInWorld`,
  `notifyBlockOfStateChange`, chunk storage array slot `null` = empty, no `Chunk.NULL_BLOCK_STORAGE`, `IProperty` has no `parseValue`
  (value found by scanning `getAllowedValues`), `EntityMinecart.getMinecart`, `EnumMinecartType`, `blockRegistry`/`itemRegistry`.
- Tick order (comments in WSim cite src_1_8): `MinecraftServer.updateTimeLightAndEntities` [545-613] -> `WorldServer.tick` [156-202]
  (totalTime+1 [184], tickUpdates [190], updateBlocks [192] skipped: no players, sendQueuedBlockEvents [201]) -> `WorldServer.updateEntities`
  [443-453]. Same order as 1.12. Idle counter: 1.8.9 stops entity ticking after **1200** gt without players (1.12: 300); we call
  `resetUpdateEntityTick()` every tick ("always ticking").
- ZeroRandom as `World.rand`; rules doTileDrops / doEntityDrops false, randomTickSpeed 0, doMobSpawning false.
- TNT ignition angle: `EntityTNTPrimed(world,x,y,z,igniter)` uses `Math.random()` [EntityTNTPrimed:22-26] (not World.rand). An
  `IWorldAccess.onEntityAdded` listener (called by `World.spawnEntityInWorld` right after construction [World:889]) rewrites motionX/Z with
  angle 0 (`-(float)sin(0)*0.02F` = -0.0, `-(float)cos(0)*0.02F`) for TNT spawned during the run.
- Chunk-level writes (`silentSet`) use `ExtendedBlockStorage` directly, as before; note blocks get a `TileEntityNote`.
- 1.8.9 piston state string has no `src` getter: read from private `shouldHeadBeRendered`.

## DumpBoxes / DumpProps differences (boxes18.h vs boxes12.h)
- Same names: `BoxRow`, `BOXROWS`, `NBOXROWS` (197 rows, key = oracle state string), `SIN_TABLE_BITS`, `ASINE_TAB_BITS`, `COS_TAB_BITS`
  (tables identical to 1.12), `FRAC_BIAS_BITS`. In 1.8.9 only `SIN_TABLE` is a named field; the atan2 tables are `field_181164_e/_f`, `field_181163_d`
  (found by type); atan2 is used by `EntityMinecart:276`.
- No VoxelShape / isActualState: each state is placed at the origin and `addCollisionBoxesToList` is called (neighbours air). Walls: 32 rows
  keyed (up,n,e,s,w); connections are realised by neighbour sandstone (`up` does not matter for 1.8 boxes). Observer/glazed terracotta rows gone.
- NEW (1.8-only hazard) `BOUNDS_INIT` (class-init fields per block) and `BBSROWS` (fields after `setBlockBoundsBasedOnState` per state):
  see [H] below.
- `props.txt`: same columns as 1.12 plus `opq=`, `solid=`, `blocksMov=`; push reaction = `Block.getMobilityFlag()` (NORMAL/DESTROY/BLOCK);
  `top=` = `World.doesBlockHaveSolidTopSurface`; note-block instruments only harp/bd/snare/hat/bass.

## [H] points / things the C port must know
- [H] **Mutable block bounds**: `Block.minX..maxZ` are shared fields. `Block.getCollisionBoundingBox` [Block:307] uses the current fields. Slab,
  trapdoor, wall, fence gate, piston base/head refresh them from the world first; **anvil does not** [BlockAnvil:77] (full cube unless something
  called `setBlockBoundsBasedOnState`), and `BlockPistonMoving.getBoundingBox` [167] asks the carried block, so a carried anvil/slab uses stale
  fields. The oracle reproduces this exactly; boxes18.h only gives the data (BOUNDS_INIT, BBSROWS), the C engine must model the mutation.
- [H] TNT angle = 0 (cannot seed `Math.random()`); explosions / anvil damage roll / multi-source hopper minecart are out of scope as in 1.12.
- [H] Assumed: all chunks loaded, entities always tick, no players, no weather/mobs/villages/tracker, randomTickSpeed 0.
- [H] Scenario `tnt_duper` does NOT duplicate in 1.8.9 (cause not analysed); `rail_line` wall moves with its raw stored state (all connections false).
- Test coverage here: only 6 converted cases remain (most of the 46 use observers). Skipped: 1, 10 G terracota, 10gt_e, 11, 13, 14, 15, 16, 17,
  18, 2, 20, 21, 22, "25 9GT ENGINE", 29, 3, 36, 37, 4, 41, 45, "5 push limit 12", "6 push limit 13", 7, 8, 9, "PL2 obsv triug",
  "Piston directionality", caterpillar, clockin, "obsrv stack", pinhole_* (7), pl2 (observers / glazed terracotta / entity / honey).
- Smoke (oracle only, no C): 6 cases, 10+10 random block, 150 ENTS, 60 ENT+HEAVY, 20 FLOOR scenarios: 0 JAVA-ERROR; pistons extend/retract
  (piston_extension TEs seen), sand lands, minecarts/TNT move.
