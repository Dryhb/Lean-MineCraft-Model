# MC1.15 / Core_tnt oracle (real 1.15.2 server code, headless)

Status 2026-12-11 (oracle unchanged since the tag fix of 2026-12-10). Tags: [P'] checked in this session, [H] not checked.

## Build / run
    oracle/run.sh WSim start.txt trigger.txt maxTicks > trace.txt     # one RUN per manual / observer run, JSON line per tick
    oracle/run.sh WSim --batch batch.txt                              # lines: start trigger maxTicks outFile (one JVM, fresh world per run)
    oracle/run.sh DumpShapes ../c/engine/blockshapes115.h   oracle/run.sh DumpMth ../c/engine/mthtables115.h   oracle/run.sh CollideCheck q.txt
    tests/wsim_check.py cases|random ...   (ORACLE_ONLY=1: oracle alone; UMC=/path/umcases: C binary)      tests/vox_check.sh
run.sh: classpath = `out/shadow` : `ai/Other_MC_version/mappings_1_15/server_mojang.jar` (official 1.15.2 server.jar remapped to Mojang names,
PREP.md) : `out/cls`; Prism jre-legacy (Java 8) under `systemd-run MemoryMax=6G MemorySwapMax=0`; javac 21 `-source 8 -target 8`. Relative
file arguments work (user.dir is kept). Stdout = the trace only (log4j status output is switched off; the jar's logging does not reach stdout).
~0.15 s per scenario of 30 ticks after a ~3 s start (46 cases: 7 s).

## How the world is built (WSim.java) [P']
* `FLevel extends ServerLevel`: the REAL ServerLevel constructor runs. Its chunk-source lambda `new ServerChunkCache(...)` resolves to the
  SHADOW class `shadow/net/minecraft/server/level/ServerChunkCache.java` (compiled to out/shadow, earlier on the classpath than the jar):
  infinite world of empty `LevelChunk`s created on demand, every chunk entity-ticking and ticking (= "always ticking"), no light work
  (`LevelLightEngine` no-op subclass), no saving, no generator, `tick()` empty. The real one needs ChunkMap / threads / region files.
* `MinecraftServer` = Unsafe-allocated `DedicatedServer` (fields set: settings.maxWorldSize, gameType, playerList with an empty `players`
  list, scoreboard, empty `LootTables` (no drops; a null table NPEs in `Block.getDrops`)). No players.
* `Level.random` = `ZeroRandom` (every draw 0). `PrimedTnt(level,x,y,z,owner)` draws `level.random.nextDouble() * (float)(2 pi)` = 0
  [PrimedTnt:34-36] -> kick (-sin 0 * 0.02, 0.2F, -cos 0 * 0.02) with NO hook (1.15 uses the level's random; 1.12 used Math.random()).
  Entity-own `random` fields (Entity.random) are not zeroed: unused by the modelled entities [H].
* game rules: doTileDrops, doEntityDrops, doMobSpawning, doDaylightCycle, doWeatherCycle false; randomTickSpeed 0.
* Tick = the real `ServerLevel.tick(BooleanSupplier)` [ServerLevel:206-410], with `emptyTime` (private, `> 300` stops entity ticking [ServerLevel:339])
  reset to 0 before each call (always ticking). Phases in vanilla order [P' read, executed by the real code]: world border; weather (rule off);
  `tickTime` gameTime+1 [Level:994]; `chunkSource.tick` (shadow no-op); `blockTicks.tick()` then `liquidTicks.tick()` [ServerLevel:313-316,
  ServerTickList]; raids; wandering trader (doMobSpawning off); `runBlockEvents` [ServerLevel:1157] (single drain loop: events queued while
  processing run in the same loop); entities: global entities, then `entitiesById` iteration (insertion order, `tickNonPassenger`),
  `toAddAfterTick` [ServerLevel:398], `tickBlockEntities` [Level:448]. `handlingTick` is true only until after runBlockEvents (it matters for
  `PistonBaseBlock.checkIfExtend` [PistonBaseBlock:130]).
* Start: blocks are written silently into the chunk sections (no update, no onPlace, no BE, first line wins, air lines skipped), then entities
  (given position = position after the constructor: `setPos(x,y,z)` is re-applied, `xo,yo,zo = pos`; Entity id counter reset to 0 so ids are
  1,2,... in creation order like the C), then triggers in file order: poke = `setBlock(p, state, 3)`, pulse = setBlock redstone_block + removal
  (flag 3) after tick 1, fire = `getBlockTicks().scheduleTick(p, OBSERVER, 2)`, update = `Level.neighborChanged(p, AIR, p)`.
  Runs: `manual` if any non-noauto trigger or no observer, then one `observer x y z` run (fire only) per observer line unless `noauto` (as drv_cases.c).

## Input syntax = drv_cases.c (unchanged)
`x y z block k=v ...` (booleans 0/1), `entity ...` lines (falling_block / minecart types / primed_tnt, see drv_cases.c header), triggers
`poke x y z block..` / `pulse` / `fire` / `update` / `noauto`. Accepted C-side names mapped to 1.15: `piston sticky=1` = sticky_piston, `piston_head sticky=` =
property type=sticky|normal; `waterlogged` is forced false (1.15 coral fans default to true; C5). 1.15 has NO negative y: shift test cases by +100 (wsim_check does).
Wall sides `none|low|tall` are accepted and mapped to 1.15 booleans (none -> false, low/tall -> true; the distinction does not exist in 1.15).

## Trace format = drv_cases.c printTick
`RUN <label>` then per tick `{"t":T,"oos":null,"blocks":[[x,y,z,"state"],...],"entities":[...],"log":[]}` (t = 0 after triggers, then 1..maxTicks).
* state string = block path + `[prop=value,...]` sorted by property name, `waterlogged` omitted (same as bsStr). Differences in 1.15 states:
  cobblestone_wall `east/north/south/west` are `true|false` (26.3: none/low/tall); `piston_head`/`moving_piston` have `type`, no other change;
  note_block `instrument` has all 1.15 values (harp, basedrum, snare, hat, bass, flute, bell, guitar, chime, xylophone) and is RECOMPUTED by the game
  (a start note block with instrument=harp over stone turns to basedrum after an update: the C must model that); tnt `unstable` = false.
* blocks: oracle sorts by (y,z,x); the C prints in its touched-cell list order: compare sorted. All non-air blocks of the world are listed.
* entities (only if any): by Entity id = creation order, like the C. Doubles are printed with `Double.toString` (round-trip), C with `%.17g`:
  compare as parsed doubles (wsim_check does, bits). falling_block `[id,"falling_block",x,y,z,"state",vx,vy,vz,time,onGround,fallDistance]`;
  primed_tnt `[id,"primed_tnt",x,y,z,vx,vy,vz,onGround,fallDistance,fuse]` (fuse = `getLife()`); minecarts `[id,type,x,y,z,vx,vy,vz,onGround,fallDistance,yRot,flipped,{fuel,push,enabled,signal,slots}]`
  (`flipped` = AbstractMinecart.flipped; furnace push = [xPush,0.0,zPush]; signal = `getRedstoneSignalFromContainer`). Other entity types (items from
  explosions, ...) print `[id,type,x,y,z]` only.
* `"log":[]` always: the C's ghost log (writes / scheduled ticks / events / BEs) has no oracle equivalent (not compared).
* oracle-only extra keys (ignored by the compare): `"bes"` = block entities `[x,y,z,"piston",movedState,dir,extending,isSourcePiston,progressBits,progressOBits,lastTicked]`;
  `"ticks"` = pending block ticks `[x,y,z,block,absoluteTime,priority]` in TreeSet (execution) order (liquid ticks not listed); `"events"` = size of the block-event queue after the tick.
* TNT explosion: the oracle runs the real explosion (blocks destroyed, items); the C stops there (oos abort-oos). wsim_check ignores the C trace from its first abort line.

## Data headers (c/engine/blockshapes115.h, mthtables115.h) [P']
Same layout as the 26.3 ones (VS tables; BSH_KEYS = {key, collision, "sup"}). Changes: (1) `sup` = `getOcclusionShape(EmptyBlockGetter, ZERO)`:
1.15 has no getBlockSupportShape, `Block.isFaceSturdy` uses the occlusion shape [Block:396-412] [H whether the C's support-shape uses all map to this]; (2) walls: 32 keys
with boolean sides (490 keys / 102 shapes vs 620 / 66 in 26.3: note_block 250 keys because the five 26.3-supported instruments only, gates/trapdoors/walls 32 each);
(3) mthtables115.h: a few ASIN/COS table entries (4 table lines of ~5550) differ from the 26.3 file by 1 ulp (presumably Math.cos of Java 8 vs 25) [H cause]; SIN table identical. The tables are computed at class-init
with `Math.cos`: **the 1.15 game on another JVM may produce other last bits** [H which JVM the target game uses].
`tests/vox_check.sh` (2026-12-11): the ported umvox.h (1.15 forAllBoxes order, IndirectMerger, findBits, Shapes.create, moving head
`SHORT = !extending`) agrees with CollideCheck on 2 x 200,800 query lines incl. walls and moving-piston shapes [P'].

## First signal: 26.3 C vs oracle (historical, before the port; all causes fixed since)
* 46 test cases + 300 random piston-only scenarios (pistons, slime, sandstone, glass, redstone, observers, terracotta; 40 ticks): 0 differences [P'].
* 60 random scenarios with all blocks, 30 ticks: 21 differ. Causes seen: (a) note_block instrument recomputed in 1.15; (b) a stray `piston_head` without base is
  removed by 26.3 (updateShape) but stays in 1.15; (c) FallingBlockEntity(level,x,y,z,state) spawns at y + (1.0F - 0.98F)/2 [FallingBlockEntity:61] (26.3: y);
  (d) PrimedTnt kick uses the double 0.02 (26.3 C: float 0.02F); (e) walls (boolean sides), (f) coral fan waterlogged default (handled in the oracle).
  Not analysed: rail poke differences at tick 0 (powered_rail shape), minecarts. ENTS runs abort at TNT explosions as designed.

## Not ported / [H]
* The 26.3 entity oracle (EntSim.java, ent_check.sh, ent_test.c) and the hand-derived run_tests.py/tests.json were removed (2026-12-11): WSim covers entities.
* tests/ ORACLE_ONLY coverage: pistons extend/retract, sand falls and lands, minecarts move (furnace/chest/hopper), TNT primes/burns/explodes, 0 Java errors in 46+50+25+25+50 scenarios [P'].
  Not covered: honey/slime entity effects, rail logic mutation checks, long runs.
* Block events with `server.getPlayerList().broadcast` use an empty list; liquids are not modelled (waterlogged false); chunk border / unloaded-chunk effects do not exist in the shadow (everything loaded).
* The oracle ignores `Entity.random`, `Level.random` consumers other than via ZeroRandom; draws that depend on the RNG value (not on its use) are 0 by design.

## Fix 2026-12-10: block tags bound
The first version never bound BlockTags (walls, rails, leaves, fences were EMPTY tags: WallBlock.connectsTo, FenceGateBlock in_wall,
rail support / minecart rail tests silently took the "not in tag" path; LESSONS §3). `WSim.bindTags()` (called right after
Bootstrap.bootStrap()) loads data/minecraft/tags from the server jar through a SimpleReloadableResourceManager + FileResourcePack and
TagManager.reload, as a real server does on data-pack load; it throws if WALLS, RAILS or LEAVES is still empty. Found by the C-port
agent (FLOOR mismatches 42 -> 3 / 150 with the fix). Traces produced before this fix are invalid for walls, gates, rails and leaves.
