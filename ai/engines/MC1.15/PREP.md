# MC1.15 preparation (2026-12-10; historical: the model Core_tnt was built on it, see Core_tnt/README.md)

Tags: [V] verified in this prep, [H] unverified.

## 1. Version [V]
`ai/Other_MC_version/server_1_15.jar` = **1.15.2** (version.json: id 1.15.2, world_version 2230, protocol 578, built 2020-01-17).
sha1 bb2b6b1aefcd70dfd1892149ac3a215f6c636b07 = the official server.jar of the Mojang manifest. It is a PLAIN (non-bundler) obfuscated
server jar; the libraries are inside (it/unimi, io/netty, com/google, org/apache incl. log4j, com/mojang brigadier/datafixers, joptsimple).
No external classpath needed.

## 2. Mappings [V]
Official Mojang ProGuard file: `https://piston-data.mojang.com/v1/objects/8ccf85df7a3a1f1119352b21e9a2f6894f6c3f3a/server.txt`
(sha1 8ccf85df7a3a1f1119352b21e9a2f6894f6c3f3a; via version_manifest_v2 -> 1.15.2.json (sha1 e9d0adb8...) -> downloads.server_mappings).
Saved in `ai/Other_MC_version/mappings_1_15/` (server.txt, manifest.json, 1.15.2.json). 3861 classes, 13663 fields, 31474 methods.
Local variable and parameter names do not exist in 1.15 (decompiled source has var0/var1...; the 26.3 source has real names).

## 3. Remap [V]
Own tool `ai/engines/MC1.15/tools/RemapMojang.java` (ProGuard txt -> JDK internal ASM ClassRemapper, hierarchy-aware lookup, descriptors
converted to obf form; libraries/resources copied; signature files dropped):

    P=$HOME/.var/app/org.prismlauncher.PrismLauncher/data/PrismLauncher/java; JC=$P/java-runtime-delta/bin   # JDK 21
    X="--add-exports java.base/jdk.internal.org.objectweb.asm=ALL-UNNAMED --add-exports java.base/jdk.internal.org.objectweb.asm.commons=ALL-UNNAMED"
    M=ai/Other_MC_version
    $JC/javac $X -d $M/mappings_1_15/remap_out ai/engines/MC1.15/tools/RemapMojang.java
    systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 $JC/java $X -Xmx4g -cp $M/mappings_1_15/remap_out \
      RemapMojang $M/server_1_15.jar $M/mappings_1_15/server.txt $M/mappings_1_15/server_mojang.jar

Result `mappings_1_15/server_mojang.jar`: 3611 net/minecraft classes, no obfuscated top-level class left (the former root classes
zz/zy are gone), javap -p of all of net/minecraft shows no leftover 1-2 letter members except real names (x,y,z,id) and generics (Tuple A,B).
PistonBaseBlock, PistonStructureResolver, PistonMovingBlockEntity, Level, ServerLevel exist.

## 4. Decompile [V]
    mkdir cls; unzip -q server_mojang.jar 'net/minecraft/*' -d cls      # (scratch dir)
    systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 $JC/java -Xmx4g -jar ai/../Minecraft_model/tools/vineflower.jar \
      -e=mappings_1_15/server_mojang.jar cls ai/Other_MC_version/src_1_15
    find src_1_15 -name '*.java' | xargs sed -i -E 's#[[:space:]]*/\* \$VF was: [^*]*\*/##g'
Output: `ai/Other_MC_version/src_1_15/net/minecraft/**`, 2425 files, 310284 lines before and after the VF-comment strip (identical). Git-ignored.
Pass the dir that CONTAINS `net/` (not `net/`). Vineflower vars: var0.. (no LocalVariableTable).

## 5. Runtime and classpath [V]
Run: Prism `java/jre-legacy/bin/java` (1.8.0_202). Compile harnesses with the JDK 21 javac `-source 8 -target 8 -nowarn -Xlint:-options`
(`$P/java-runtime-delta/bin/javac`). Classpath = `server_mojang.jar` alone. Prism meta only has 1.12.2/1.13.2/1.20+ json, not 1.15, not needed.

## 6. Smoke test [V]
`tools/Smoke.java` (net.minecraft.server.Bootstrap.bootStrap(); Blocks.PISTON.defaultBlockState()):
`state=Block{minecraft:piston}[extended=false,facing=north] push=BLOCK obsidian=NORMAL honey=Block{minecraft:honey_block}` (obsidian is
NORMAL by material; PistonBaseBlock.isPushable special-cases it, PistonBaseBlock.java:256). Harmless log4j "Unrecognized conversion specifier"
ERROR lines on stderr (no log4j2 plugin cache after remap/merge); redirect or ignore. Bootstrap redirects System.out: keep a saved PrintStream.

## NEXT STEP (a): ORACLE agent
Goal: full-world oracle like MC1.12 `oracle/WSim.java` (real WorldServer subclass, Unsafe-allocated server/PlayerList, empty generator, no
saving, tick phases, bit-exact compare per tick on random worlds). 1.15 is much closer to 1.12 than to 26.3 here (no entity manager).
- Subclass `net.minecraft.server.level.ServerLevel` (ctor: MinecraftServer, Executor, LevelStorage, LevelData, DimensionType, ProfilerFiller,
  ChunkProgressListener; ServerLevel.java:167). Allocate MinecraftServer/DedicatedServer with sun.misc.Unsafe (as WSim does) [H: the ctor
  touches server.getPlayerList/getFolder/getFixerUpper/getStructureManager lazily inside the chunk-source lambda; the lambda builds a
  real ServerChunkCache, so better build the Level via the protected `Level(LevelData, DimensionType, BiFunction<Level,Dimension,ChunkSource>,
  ProfilerFiller, boolean)` (Level.java:88) with an own ChunkSource that returns pre-made LevelChunk(Level, ChunkPos, ChunkBiomeContainer)
  (LevelChunk.java:84) -- then ServerLevel itself can be bypassed with a FakeLevel as the 26.3 EntSim.FakeLevel does].
- Choose: (i) FakeServerLevel extends ServerLevel (needed for the real tick order: ServerLevel.tick :206 = border, weather, time,
  chunkSource.tick, `blockTicks.tick(); liquidTicks.tick()` (:~315), `runBlockEvents()` (:1158), globalEntities, entitiesById loop (:351), toAddAfterTick,
  `tickBlockEntities()` (:403)); override/avoid weather, raids, wanderingTraderSpawner, players, chunk loading, `getChunkSource()`.
  Needs ChunkSource.isTickingChunk (Level.tickBlockEntities checks it, Level.java:~462) and `ChunkHolder` free chunks; LevelChunk.getFullStatus
  is checked in setBlock for sendBlockUpdated (Level.java:~184) [H: override sendBlockUpdated, or give a stub ChunkHolder].
- Block ticks: `ServerTickList` (world/level/ServerTickList.java, tick() :50, TreeSet by time/priority/id) -- built by ServerLevel from
  a Predicate; check the ctor lines before faking.
- Entity storage: per-chunk `LevelChunk.entitySections[16]` (ClassInstanceMultiMap) + `ServerLevel.entitiesById` (Int2ObjectLinkedOpenHashMap)
  [V: LevelChunk.java:67, ServerLevel.java:143]; entities near unloaded chunks do not tick (as 1.12): load chunks >= 32 around.
- Which 26.3 pieces transfer: `MC26.3/Core_tnt/oracle/EntSim.java` dump/compare structure and block/entity state printing (class names
  differ: no Level.getEntities(EntityTypeTest) / AbortableIterationConsumer, no LevelEntityGetter in 1.15; use EntityGetter.getEntities
  (EntityGetter.java:22,24) as the query hook), `DumpShapes` (VoxelShapes: 1.15 `net.minecraft.world.phys.shapes.*`, check `Shapes`),
  `DumpMth` (Mth tables, 1.15 `util/Mth`). From 1.12 WSim: ZeroRandom, EmptyGen/NoLoader stubs, Unsafe tricks, Boot (System.out restore),
  run.sh (mind: classpath is just server_mojang.jar, J8 runtime, `-source 8`).
- Random: PrimedTnt ctor draws `random.nextDouble()` (PrimedTnt.java:34-35); the model sets random = 0 [H] (use a ZeroRandom `Random`
  on Level.random). Piston sound randoms (PistonBaseBlock.java:188,247) are irrelevant (null player, ignored).
- Dump format: keep 26.3's so tests/ent_check-style scripts can compare.

## NEXT STEP (b): ENGINE DOWNGRADE agent
    python3 ai/engines/tools/new_model.py MC1.15 Core_tnt --from MC26.3/Core_tnt     # then point "_src" at ai/Other_MC_version/src_1_15
Then re-run `javarefs.py --annotate`; every broken anchor must be re-pointed (1.15 files have no `var` names; cite line numbers).
Checklist with first findings (26.3 = ai/src/net/minecraft, 1.15 = ai/Other_MC_version/src_1_15/net/minecraft; [V] = read, [H] = not checked):
1. Piston: PistonBaseBlock 383 -> 423 lines. checkIfExtend :112 (26.3 :93), getNeighborSignal :142 takes Level (26.3 SignalGetter :116),
   triggerEvent :167 (26.3 :139), isPushable :254 (obsidian explicit :256). Re-read moveBlocks and the neighbour-update calls after the move [V
   existence, H content]. PistonMath is 69 lines (26.3: 27) [H: different content]. PistonHeadBlock 171 vs 139.
2. PistonStructureResolver 211 vs 204 lines: limit 12 (:98,116,164), sticky = slime/honey via `isStickyBlock` :65 and `canStickToEachOther` :68
   (honey and slime do NOT stick to each other) [V]; 26.3 has the same concept [H: compare logic line by line, popped/IMMOVEABLE tests].
3. PistonMovingBlockEntity: 1.15 implements `TickableBlockEntity` (:26), `tick()` :288, `finalTick()` :267, `moveCollidedEntities` :86,
   `moveStuckEntities` :166, honey check :192 [V]; 26.3 has a static tick(Level,...) (:30 region): rewrite the entity push, block-entity ticking
   order (below).
4. Neighbour updates: 1.15 has NO NeighborUpdater (no CollectingNeighborUpdater/InstantNeighborUpdater: those are only in 26.3's
   world/level/redstone). `Level.updateNeighborsAt` :263 calls neighborChanged immediately/recursively in order W,E,D,U,N,S; with
   `updateNeighborsAtExceptFromFacing` :272 [V]. Shape updates: Level.setBlock :158 does `updateIndirectNeighbourShapes`/`updateNeighbourShapes`
   inline (flag 16 = skip, :~203); flag 64 = moved-by-piston. Drops all depth-limiting/queue logic of 26.3 [H: confirm no depth cap].
5. Scheduled ticks: `ServerTickList` (TreeSet + HashSet, :33-37) + `TickNextTickData`/`TickPriority`, called in ServerLevel.tick right after
   the chunk source and before raids/blockEvents (ServerLevel.java:~313-316); 26.3 uses `world/ticks/LevelTicks` [V]. Per-tick max 65536 [H].
6. ServerLevel.tick order [V, :206-410]: world border, weather, sleep, time, chunkSource.tick, tickPending (block then liquid ticks), raid,
   wanderingTrader, blockEvents (`runBlockEvents` :1158, `blockEvents` is an ObjectLinkedOpenHashSet, one drain loop; events queued
   during processing are processed in the same loop), entities: globalEntities (:338) then `entitiesById` iteration (:351), passengers,
   `toAddAfterTick` (:398), `tickBlockEntities()` (:403). 26.3 has block events as double-buffered list per depth [H].
7. Block entities: `Level.tickBlockEntities` :448 iterates `tickableBlockEntities`, adds `pendingBlockEntities` after; needs isTickingChunk [V].
8. Entities: no entity sections/EntityLookup; per-chunk `entitySections` (LevelChunk:67), `Level.getEntities` via chunk columns, AABB
   iteration order = chunk x,z then section y then list order [H, read LevelChunk.getEntities / Level.getEntities]. Entity tick order = insertion
   order of `entitiesById` (LinkedOpenHashMap) [V]. Passengers via `tickNonPassenger :571`/`tickPassenger :594`.
9. VoxelShapes: 1.15 `world/phys/shapes/*` (check: BitSetDiscreteVoxelShape, CubeVoxelShape, Shapes.collide) vs 26.3; re-dump with DumpShapes
   on the 1.15 jar; Block.getCollisionShape signature differs (CollisionContext in 1.15) [H]. Entity.move/collision (`Entity.collide`) [H].
10. Honey/slime: HoneyBlock exists (HoneyBlock.java:19) [V]: 1.15.2 has honey; behaviours (stick, entity slide) [H].
11. Blocks of the 26.3 Core_tnt model: present in 1.15 [V by file existence]: SlimeBlock, HoneyBlock, ObserverBlock, NoteBlock, RedstoneLampBlock,
    TrapDoorBlock, FenceGateBlock, WallBlock, AnvilBlock, FallingBlock/GravelBlock, RailBlock/PoweredRailBlock/DetectorRailBlock,
    LeavesBlock, TntBlock, BaseCoralFanBlock (dead_tube_coral_fan: Material.STONE noCollission instabreak, Blocks.java:1841; push reaction =
    STONE material -> NORMAL [H]; the 26.3 ordering is PUSH_PULL), obsidian (Material STONE, special-cased in isPushable). Redstone wire signal
    rules: 1.15 uses `RedStoneWireBlock` recursion, not the wire evaluator (RedstoneWireEvaluator is 26.3 only) [H if wire is in the model].
    Oak leaves: popped? 1.15 Material.LEAVES push reaction DESTROY [H]. Observer/rail/anvil/trapdoor re-read per LESSONS section 6.
    Oak slab, cobblestone wall: block-state set differs (1.15 wall has up/north/east/south/west with boolean sides) [H].
12. TNT: `TntBlock` (onPlace/neighborChanged prime, `explode`), PrimedTnt ctor random kick (:34-35, 0.2 y, 80 fuse) [V partly]; Explosion class
    `world/level/Explosion.java` exists (scope stays: explosion = stop 253).
13. Minecarts: `world/entity/vehicle/AbstractMinecart` (no MinecartBehavior classes: OldMinecartBehavior/NewMinecartBehavior are 26.3 only [H]),
    so port the 1.15 AbstractMinecart.tick directly (rails, `moveAlongTrack`, slowdown per type) [H].
14. Data components, feature flags, `Level.getBlockEntity` pending semantics, Block.updateShape signature (1.15: updateShape(state, dir, neighbourState,
    LevelAccessor, pos, neighbourPos)) [H]. isRedstoneConductor(state, getter, pos) :128 BlockState [V].
15. Mth sin/cos tables: re-dump with DumpMth from 1.15 (Mth.sin in 1.15 uses the same 65536 table [H]).
16. Update LESSONS.md section 12 items and tests: expectations must be re-derived through the oracle (a), not copied from 26.3.
