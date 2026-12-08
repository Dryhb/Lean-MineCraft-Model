import net.minecraft.SharedConstants;
import net.minecraft.server.Bootstrap;
import net.minecraft.core.BlockPos;
import net.minecraft.core.Direction;
import net.minecraft.world.entity.Entity;
import net.minecraft.world.entity.item.FallingBlockEntity;
import net.minecraft.world.level.BlockGetter;
import net.minecraft.world.level.EmptyBlockGetter;
import net.minecraft.world.level.Level;
import net.minecraft.world.level.block.Block;
import net.minecraft.world.level.block.Blocks;
import net.minecraft.world.level.block.entity.BlockEntity;
import net.minecraft.world.level.block.piston.MovingPistonBlock;
import net.minecraft.world.level.block.piston.PistonMovingBlockEntity;
import net.minecraft.world.level.block.state.BlockState;
import net.minecraft.world.level.border.WorldBorder;
import net.minecraft.world.damagesource.DamageSources;
import net.minecraft.world.phys.AABB;
import net.minecraft.world.phys.Vec3;
import net.minecraft.world.phys.shapes.*;
import java.io.*;
import java.lang.reflect.*;
import java.util.*;
import java.util.function.Predicate;

/* ENTITY ORACLE (Core_entities steps 3-4): runs the REAL 26.3 FallingBlockEntity / Entity.move / PistonMovingBlockEntity
   entity code against a minimal fake Level (allocated without its constructor; block states, block entities, entities and
   gameTime served from maps). The fake level is NOT a ServerLevel, so FallingBlockEntity.tick skips its landing branch
   (placement / discard): the oracle checks the MOTION (gravity, drag, collisions incl. moving-piston shapes and NOCLIP,
   onGround, supporting block, fallDistance, slime stepOn, honey slide, piston pushes / bounce / honey drag, limits).
   Also: `pure` mode prints hasLargeCollisionShape and toAabbs of every state of the table.
   Usage: ./run.sh EntSim scen.txt  (format: see tests/ent_test.c)   |   ./run.sh EntSim pure */
public class EntSim {
  static Map<String, BlockState> STATES = new HashMap<>();
  static String bits(double d) { return String.format("%016x", Double.doubleToRawLongBits(d)); }
  static double hx(String t) { return Double.longBitsToDouble(Long.parseUnsignedLong(t, 16)); }

  static Object UNSAFE;
  static Object alloc(Class<?> c) throws Exception {
    if (UNSAFE == null) { Class<?> u = Class.forName("sun.misc.Unsafe"); Field f = u.getDeclaredField("theUnsafe"); f.setAccessible(true); UNSAFE = f.get(null); }
    return UNSAFE.getClass().getMethod("allocateInstance", Class.class).invoke(UNSAFE, c);
  }

  public static class FakeLevel extends Level {
    private FakeLevel() { super(null, null, null, null, false, false, 0L, 0); }
    public Map<BlockPos, BlockState> blocks;
    public Map<BlockPos, BlockEntity> bes;
    public List<Entity> ents;
    public long time;
    public WorldBorder border;
    public DamageSources ds;
    @Override public BlockState getBlockState(BlockPos p) { return blocks.getOrDefault(p, Blocks.AIR.defaultBlockState()); }
    @Override public BlockEntity getBlockEntity(BlockPos p) { return bes.get(p); }
    @Override public BlockGetter getChunkForCollisions(int x, int z) { return this; }
    @Override public List<Entity> getEntities(Entity except, AABB bb, Predicate<? super Entity> sel) {
      List<Entity> o = new ArrayList<>();
      for (Entity e : ents) if (e != except && !e.isRemoved() && e.getBoundingBox().intersects(bb) && sel.test(e)) o.add(e);
      return o;
    }
    @Override public long getGameTime() { return time; }
    @Override public WorldBorder getWorldBorder() { return border; }
    @Override public DamageSources damageSources() { return ds; }
    @Override public void broadcastEntityEvent(Entity e, byte b) { }
    @Override public boolean isRainingAt(BlockPos p) { return false; }
    @Override public void playSound(Entity a, double x, double y, double z, net.minecraft.sounds.SoundEvent e, net.minecraft.sounds.SoundSource s, float v, float p) { }
    @Override public void updateNeighbourForOutputSignal(BlockPos p, Block b) { }   /* comparators only: none in the set */
    @Override public net.minecraft.world.level.material.FluidState getFluidState(BlockPos p) { return net.minecraft.world.level.material.Fluids.EMPTY.defaultFluidState(); }
    @Override public void gameEvent(net.minecraft.core.Holder<net.minecraft.world.level.gameevent.GameEvent> a0, Vec3 a1, net.minecraft.world.level.gameevent.GameEvent.Context a2) { }
    @Override public boolean setBlock(BlockPos p, BlockState s, int f, int l) { blocks.put(p.immutable(), s); return true; }
    @Override public boolean addFreshEntity(Entity e) { return true; }
  @Override public net.minecraft.world.attribute.EnvironmentAttributeSystem environmentAttributes() { return null; }
  @Override public void sendBlockUpdated(net.minecraft.core.BlockPos a0, net.minecraft.world.level.block.state.BlockState a1, net.minecraft.world.level.block.state.BlockState a2, int a3) { }
  @Override public void playSeededSound(net.minecraft.world.entity.Entity a0, double a1, double a2, double a3, net.minecraft.core.Holder<net.minecraft.sounds.SoundEvent> a4, net.minecraft.sounds.SoundSource a5, float a6, float a7, long a8) { }
  @Override public void playSeededSound(net.minecraft.world.entity.Entity a0, net.minecraft.world.entity.Entity a1, net.minecraft.core.Holder<net.minecraft.sounds.SoundEvent> a2, net.minecraft.sounds.SoundSource a3, float a4, float a5, long a6) { }
  @Override public net.minecraft.world.TickRateManager tickRateManager() { return null; }
  @Override public void explode(net.minecraft.world.entity.Entity a0, net.minecraft.world.damagesource.DamageSource a1, net.minecraft.world.level.ExplosionDamageCalculator a2, double a3, double a4, double a5, float a6, boolean a7, net.minecraft.world.level.Level.ExplosionInteraction a8, net.minecraft.core.particles.ParticleOptions a9, net.minecraft.core.particles.ParticleOptions a10, net.minecraft.util.random.WeightedList<net.minecraft.core.particles.ExplosionParticleInfo> a11, net.minecraft.core.Holder<net.minecraft.sounds.SoundEvent> a12) { }
  @Override protected net.minecraft.world.level.entity.LevelEntityGetter<net.minecraft.world.entity.Entity> getEntities() {
    final List<Entity> es = ents;
    return new net.minecraft.world.level.entity.LevelEntityGetter<Entity>() {
      public Entity get(int id) { return null; }
      public Entity get(java.util.UUID id) { return null; }
      public Iterable<Entity> getAll() { return es; }
      public <U extends Entity> void get(net.minecraft.world.level.entity.EntityTypeTest<Entity, U> type, net.minecraft.util.AbortableIterationConsumer<U> c) {
        for (Entity e : es) { U u = type.tryCast(e); if (u != null && !e.isRemoved() && c.accept(u).shouldAbort()) return; } }
      public void get(AABB bb, java.util.function.Consumer<Entity> out) { for (Entity e : es) if (!e.isRemoved() && e.getBoundingBox().intersects(bb)) out.accept(e); }
      public <U extends Entity> void get(net.minecraft.world.level.entity.EntityTypeTest<Entity, U> type, AABB bb, net.minecraft.util.AbortableIterationConsumer<U> c) {
        for (Entity e : es) { U u = type.tryCast(e); if (u != null && !e.isRemoved() && e.getBoundingBox().intersects(bb) && c.accept(u).shouldAbort()) return; } }
    };
  }
  @Override public java.util.Collection<net.minecraft.world.entity.boss.enderdragon.EnderDragonPart> dragonParts() { return null; }
  @Override public net.minecraft.world.entity.Entity getEntity(int a0) { return null; }
  @Override public net.minecraft.world.clock.ClockManager clockManager() { return null; }
  @Override public java.lang.String gatherChunkSourceStats() { return null; }
  @Override public void setRespawnData(net.minecraft.world.level.storage.LevelData.RespawnData a0) { }
  @Override public net.minecraft.world.level.storage.LevelData.RespawnData getRespawnData() { return null; }
  @Override public net.minecraft.world.level.saveddata.maps.MapItemSavedData getMapData(net.minecraft.world.level.saveddata.maps.MapId a0) { return null; }
  @Override public void destroyBlockProgress(int a0, net.minecraft.core.BlockPos a1, int a2) { }
  @Override public net.minecraft.world.scores.Scoreboard getScoreboard() { return null; }
  @Override public net.minecraft.world.item.crafting.RecipeAccess recipeAccess() { return null; }
  @Override public net.minecraft.world.level.chunk.ChunkSource getChunkSource() { return null; }
  @Override public void levelEvent(net.minecraft.world.entity.Entity a0, int a1, net.minecraft.core.BlockPos a2, int a3) { }
  @Override public net.minecraft.world.ticks.LevelTickAccess<net.minecraft.world.level.block.Block> getBlockTicks() { return null; }
  @Override public net.minecraft.world.ticks.LevelTickAccess<net.minecraft.world.level.material.Fluid> getFluidTicks() { return null; }
  @Override public int getSeaLevel() { return 0; }
  @Override public net.minecraft.core.Holder<net.minecraft.world.level.biome.Biome> getUncachedNoiseBiome(int a0, int a1, int a2) { return null; }
  @Override public net.minecraft.world.flag.FeatureFlagSet enabledFeatures() { return null; }
  @Override public java.util.List<? extends net.minecraft.world.entity.player.Player> players() { return null; }

  }


  /* Minecart scenarios: OldMinecartBehavior.tick only runs on a ServerLevel, so this fake EXTENDS ServerLevel (allocated
     without its constructor, every used method overridden). Entity storage emulates the section order of the real
     getEntities (TreeMap over SectionPos.asLong keys = signed order, append on section change via the entity's level callback).
     Block updates / scheduled ticks are not simulated: setBlock only stores the state (detector rails pressed by carts). */
  public static class FakeServerLevel extends net.minecraft.server.level.ServerLevel {
    private FakeServerLevel() { super(null, null, null, null, null, null, false, 0L, null, false); }
    public Map<BlockPos, BlockState> blocks;
    public Map<BlockPos, BlockEntity> bes;
    public List<Entity> ents;
    public TreeMap<Long, List<Entity>> secs;
    public Map<Entity, Long> secOf;
    public long time;
    public WorldBorder border;
    public DamageSources ds;
    public net.minecraft.server.ServerScoreboard sb;
    public net.minecraft.util.RandomSource rnd;
    public void track(Entity e) {
      long k = net.minecraft.core.SectionPos.asLong(e.blockPosition());
      secs.computeIfAbsent(k, x -> new ArrayList<>()).add(e); secOf.put(e, k);
      e.setLevelCallback(new net.minecraft.world.level.entity.EntityInLevelCallback() {
        public void onMove() {
          long nk = net.minecraft.core.SectionPos.asLong(e.blockPosition()); long ok = secOf.get(e);
          if (nk != ok) { secs.get(ok).remove(e); if (secs.get(ok).isEmpty()) secs.remove(ok); secs.computeIfAbsent(nk, x -> new ArrayList<>()).add(e); secOf.put(e, nk); }
        }
        public void onRemove(Entity.RemovalReason r) { }
      });
    }
    List<Entity> ordered() { List<Entity> o = new ArrayList<>(); for (List<Entity> l : secs.values()) o.addAll(l); return o; }
    @Override public BlockState getBlockState(BlockPos p) { return blocks.getOrDefault(p, Blocks.AIR.defaultBlockState()); }
    @Override public BlockEntity getBlockEntity(BlockPos p) { return bes.get(p); }
    @Override public BlockGetter getChunkForCollisions(int x, int z) { return this; }
    @Override public List<Entity> getEntities(Entity except, AABB bb, Predicate<? super Entity> sel) {
      List<Entity> o = new ArrayList<>();
      for (Entity e : ordered()) if (e != except && !e.isRemoved() && e.getBoundingBox().intersects(bb) && sel.test(e)) o.add(e);
      return o;
    }
    @Override public long getGameTime() { return time; }
    @Override public WorldBorder getWorldBorder() { return border; }
    @Override public DamageSources damageSources() { return ds; }
    @Override public void broadcastEntityEvent(Entity e, byte b) { }
    @Override public boolean isRainingAt(BlockPos p) { return false; }
    @Override public void playSound(Entity a, double x, double y, double z, net.minecraft.sounds.SoundEvent e, net.minecraft.sounds.SoundSource s, float v, float p) { }
    @Override public void updateNeighbourForOutputSignal(BlockPos p, Block b) { }
    @Override public net.minecraft.world.level.material.FluidState getFluidState(BlockPos p) { return net.minecraft.world.level.material.Fluids.EMPTY.defaultFluidState(); }
    @Override public void gameEvent(net.minecraft.core.Holder<net.minecraft.world.level.gameevent.GameEvent> a0, Vec3 a1, net.minecraft.world.level.gameevent.GameEvent.Context a2) { }
    @Override public boolean setBlock(BlockPos p, BlockState s, int f, int l) { blocks.put(p.immutable(), s); return true; }
    @Override public boolean addFreshEntity(Entity e) { return true; }
    @Override public void sendBlockUpdated(BlockPos a0, BlockState a1, BlockState a2, int a3) { }
    @Override public void playSeededSound(Entity a0, double a1, double a2, double a3, net.minecraft.core.Holder<net.minecraft.sounds.SoundEvent> a4, net.minecraft.sounds.SoundSource a5, float a6, float a7, long a8) { }
    @Override public void playSeededSound(Entity a0, Entity a1, net.minecraft.core.Holder<net.minecraft.sounds.SoundEvent> a2, net.minecraft.sounds.SoundSource a3, float a4, float a5, long a6) { }
    @Override public void levelEvent(Entity a0, int a1, BlockPos a2, int a3) { }
    @Override public void destroyBlockProgress(int a0, BlockPos a1, int a2) { }
    @Override public net.minecraft.server.ServerScoreboard getScoreboard() { return sb; }
    /* no chunk -> EntityFluidInteraction.hasFluidAndLoaded = false (dry world) */
    @Override public net.minecraft.world.level.chunk.ChunkAccess getChunk(int x, int z, net.minecraft.world.level.chunk.status.ChunkStatus st, boolean load) { return null; }
    public net.minecraft.server.MinecraftServer srv;
    @Override public net.minecraft.server.MinecraftServer getServer() { return srv; }
    public int nextId;
    @Override public int getNextEntityId() { return ++nextId; }
    @Override public net.minecraft.world.flag.FeatureFlagSet enabledFeatures() { return net.minecraft.world.flag.FeatureFlags.DEFAULT_FLAGS; }
    @Override public net.minecraft.util.RandomSource getRandom() { return rnd; }
    @Override public int getMinY() { return -64; }
    @Override public int getHeight() { return 384; }
    @Override public void updateNeighborsAt(BlockPos p, Block b) { }
    @Override public void updateNeighborsAt(BlockPos p, Block b, net.minecraft.world.level.redstone.Orientation o) { }
    @Override public void neighborChanged(BlockPos p, Block b, net.minecraft.world.level.redstone.Orientation o) { }
    @Override public void neighborChanged(BlockState s, BlockPos p, Block b, net.minecraft.world.level.redstone.Orientation o, boolean m) { }
    @Override public void setBlocksDirty(BlockPos p, BlockState a, BlockState b) { }
    @Override public void scheduleTick(BlockPos p, Block b, int d) { }
    @Override public java.util.List<net.minecraft.server.level.ServerPlayer> players() { return List.of(); }
    @Override protected net.minecraft.world.level.entity.LevelEntityGetter<Entity> getEntities() {
      final FakeServerLevel L = this;
      return new net.minecraft.world.level.entity.LevelEntityGetter<Entity>() {
        public Entity get(int id) { return null; }
        public Entity get(java.util.UUID id) { return null; }
        public Iterable<Entity> getAll() { return L.ordered(); }
        public <U extends Entity> void get(net.minecraft.world.level.entity.EntityTypeTest<Entity, U> type, net.minecraft.util.AbortableIterationConsumer<U> c) {
          for (Entity e : L.ordered()) { U u = type.tryCast(e); if (u != null && !e.isRemoved() && c.accept(u).shouldAbort()) return; } }
        public void get(AABB bb, java.util.function.Consumer<Entity> out) { for (Entity e : L.ordered()) if (!e.isRemoved() && e.getBoundingBox().intersects(bb)) out.accept(e); }
        public <U extends Entity> void get(net.minecraft.world.level.entity.EntityTypeTest<Entity, U> type, AABB bb, net.minecraft.util.AbortableIterationConsumer<U> c) {
          for (Entity e : L.ordered()) { U u = type.tryCast(e); if (u != null && !e.isRemoved() && e.getBoundingBox().intersects(bb) && c.accept(u).shouldAbort()) return; } }
      };
    }
  }

  static String dumpE(int i, Entity e) {
    Vec3 p = e.position(), v = e.getDeltaMovement();
    return "e " + i + " " + bits(p.x) + " " + bits(p.y) + " " + bits(p.z) + " " + bits(v.x) + " " + bits(v.y) + " " + bits(v.z) + " "
      + (e.onGround() ? 1 : 0) + " " + bits(e.fallDistance) + " " + (e.horizontalCollision ? 1 : 0) + (e.verticalCollision ? 1 : 0) + " " + (e.isRemoved() ? 1 : 0);
  }

  /* block tags are data (loaded with the server's datapacks): bind every vanilla block tag from the jar's
     data/minecraft/tags/block/*.json to the block holders (needed: #rails for minecarts; also #walls, #fences, ...) */
  static void bindBlockTags() throws Exception {
    java.net.URL u = EntSim.class.getClassLoader().getResource("data/minecraft/tags/block/rails.json");
    String js = u.toString(); String jarPath = js.substring("jar:file:".length(), js.indexOf("!"));
    Map<String, List<String>> raw = new HashMap<>();
    try (java.util.jar.JarFile jf = new java.util.jar.JarFile(java.net.URLDecoder.decode(jarPath, "UTF-8"))) {
      for (var en = jf.entries(); en.hasMoreElements(); ) {
        var e = en.nextElement(); String n = e.getName(); String pre = "data/minecraft/tags/block/";
        if (!n.startsWith(pre) || !n.endsWith(".json")) continue;
        var o = com.google.gson.JsonParser.parseReader(new InputStreamReader(jf.getInputStream(e))).getAsJsonObject();
        List<String> vs = new ArrayList<>();
        for (var v : o.getAsJsonArray("values")) vs.add(v.isJsonObject() ? v.getAsJsonObject().get("id").getAsString() : v.getAsString());
        raw.put("minecraft:" + n.substring(pre.length(), n.length() - 5), vs);
      }
    }
    Map<String, Set<String>> res = new HashMap<>();
    java.util.function.Function<String, Set<String>>[] rf = new java.util.function.Function[1];
    rf[0] = t -> { if (res.containsKey(t)) return res.get(t); Set<String> o = new HashSet<>(); res.put(t, o);
      for (String v : raw.getOrDefault(t, List.of())) { if (v.startsWith("#")) o.addAll(rf[0].apply(v.substring(1))); else o.add(v.contains(":") ? v : "minecraft:" + v); } return o; };
    Map<String, List<net.minecraft.tags.TagKey<Block>>> byBlock = new HashMap<>();
    for (String t : raw.keySet()) for (String b : rf[0].apply(t))
      byBlock.computeIfAbsent(b, k -> new ArrayList<>()).add(net.minecraft.tags.TagKey.create(net.minecraft.core.registries.Registries.BLOCK, net.minecraft.resources.Identifier.parse(t)));
    Method bt = net.minecraft.core.Holder.Reference.class.getDeclaredMethod("bindTags", Collection.class); bt.setAccessible(true);
    for (Block blk : net.minecraft.core.registries.BuiltInRegistries.BLOCK) {
      String id = net.minecraft.core.registries.BuiltInRegistries.BLOCK.getKey(blk).toString();
      bt.invoke(blk.builtInRegistryHolder(), byBlock.getOrDefault(id, List.of()));
    }
  }
  static net.minecraft.server.MinecraftServer SRV;
  /* a server object only for ServerLevel.getServer().debugSubscribers() (Entity.checkInsideBlocks debug hook: no subscribers) */
  static net.minecraft.server.MinecraftServer fakeServer() throws Exception {
    if (SRV != null) return SRV;
    SRV = (net.minecraft.server.MinecraftServer) alloc(net.minecraft.server.dedicated.DedicatedServer.class);
    Field f = net.minecraft.server.MinecraftServer.class.getDeclaredField("debugSubscribers");
    Object off = UNSAFE.getClass().getMethod("objectFieldOffset", Field.class).invoke(UNSAFE, f);
    UNSAFE.getClass().getMethod("putObject", Object.class, long.class, Object.class).invoke(UNSAFE, SRV, off, new net.minecraft.util.debug.ServerDebugSubscribers(SRV));
    return SRV;
  }
  static net.minecraft.world.item.Item itemOf(String n) {
    return net.minecraft.core.registries.BuiltInRegistries.ITEM.getValue(net.minecraft.resources.Identifier.withDefaultNamespace(n));
  }
  /* entity lines (+ minecart line `c i yRotBits flipped enabled fuel push slots`) and the detector rails' POWERED in B order */
  static void dumpAll(PrintWriter out, List<Entity> ents, Map<BlockPos, BlockState> blocks, List<BlockPos> dets) {
    for (int i = 0; i < ents.size(); i++) {
      Entity e = ents.get(i); out.println(dumpE(i, e));
      if (e instanceof net.minecraft.world.entity.vehicle.minecart.AbstractMinecart m) {
        StringBuilder b = new StringBuilder("c " + i + " " + String.format("%08x", Float.floatToRawIntBits(m.getYRot())) + " " + (m.isFlipped() ? 1 : 0));
        if (m instanceof net.minecraft.world.entity.vehicle.minecart.MinecartHopper h) b.append(" en ").append(h.isEnabled() ? 1 : 0);
        if (m instanceof net.minecraft.world.entity.vehicle.minecart.MinecartFurnace f) {
          try { Field ff = f.getClass().getDeclaredField("fuel"); ff.setAccessible(true); b.append(" fuel ").append(ff.getInt(f)); } catch (Exception x) { throw new RuntimeException(x); }
          b.append(" ").append(bits(f.push.x)).append(" ").append(bits(f.push.y)).append(" ").append(bits(f.push.z));
        }
        if (m instanceof net.minecraft.world.Container c) {
          b.append(" sig ").append(net.minecraft.world.inventory.AbstractContainerMenu.getRedstoneSignalFromContainer(c)).append(" ");
          for (int j = 0; j < c.getContainerSize(); j++) {
            net.minecraft.world.item.ItemStack st = c.getItem(j);
            if (j > 0) b.append(",");
            if (!st.isEmpty()) b.append(net.minecraft.core.registries.BuiltInRegistries.ITEM.getKey(st.getItem()).getPath()).append("*").append(st.getCount());
          }
        }
        out.println(b);
      }
    }
    for (int i = 0; i < ents.size(); i++) if (ents.get(i) instanceof net.minecraft.world.entity.item.PrimedTnt p) out.println("n " + i + " " + p.getFuse());
    if (!dets.isEmpty()) { StringBuilder b = new StringBuilder("r"); for (BlockPos p : dets) b.append(" ").append(blocks.get(p).getValue(net.minecraft.world.level.block.DetectorRailBlock.POWERED) ? 1 : 0); out.println(b); }
  }
  public static void main(String[] a) throws Exception {
    SharedConstants.tryDetectVersion(); Bootstrap.bootStrap();
    for (Block blk : DumpShapes.blocks()) for (BlockState s : blk.getStateDefinition().getPossibleStates())
      if (DumpShapes.wanted(s)) STATES.put(DumpShapes.key(s), s);
    PrintWriter out = new PrintWriter(new BufferedWriter(new OutputStreamWriter(System.out), 1 << 16));
    if (a.length < 2 || !a[1].equals("notags")) bindBlockTags();
    /* item default components (max stack size ...) are bound by the server's resource load: do the same from the vanilla lookup */
    for (var pc : net.minecraft.core.registries.BuiltInRegistries.DATA_COMPONENT_INITIALIZERS.build(net.minecraft.data.registries.VanillaRegistries.createWorldLookup())) pc.apply();
    if (a[0].equals("pure")) {   /* hasLargeCollisionShape + toAabbs per state, in table order */
      List<String> keys = new ArrayList<>();
      for (Block blk : DumpShapes.blocks()) for (BlockState s : blk.getStateDefinition().getPossibleStates()) if (DumpShapes.wanted(s)) keys.add(DumpShapes.key(s));
      for (String k : keys) {
        BlockState s = STATES.get(k);
        StringBuilder b = new StringBuilder(k + " " + (s.hasLargeCollisionShape() ? 1 : 0));
        for (AABB x : s.getCollisionShape(EmptyBlockGetter.INSTANCE, BlockPos.ZERO).toAabbs())
          b.append(" ").append(bits(x.minX)).append(",").append(bits(x.minY)).append(",").append(bits(x.minZ)).append(",").append(bits(x.maxX)).append(",").append(bits(x.maxY)).append(",").append(bits(x.maxZ));
        out.println(b);
      }
      for (String n : new String[]{"stone", "dirt", "cobblestone", "redstone", "iron_ingot", "ender_pearl", "snowball", "egg", "bucket", "diamond_sword", "iron_shovel", "saddle"})
        out.println("item " + n + " " + new net.minecraft.world.item.ItemStack(itemOf(n)).getMaxStackSize());
      out.flush(); return;
    }
    Constructor<FallingBlockEntity> fctor = FallingBlockEntity.class.getDeclaredConstructor(Level.class, double.class, double.class, double.class, BlockState.class);
    fctor.setAccessible(true);
    Field progress = PistonMovingBlockEntity.class.getDeclaredField("progress"); progress.setAccessible(true);
    Field progressO = PistonMovingBlockEntity.class.getDeclaredField("progressO"); progressO.setAccessible(true);
    Method mce = PistonMovingBlockEntity.class.getDeclaredMethod("moveCollidedEntities", Level.class, BlockPos.class, float.class, PistonMovingBlockEntity.class); mce.setAccessible(true);
    Method mse = PistonMovingBlockEntity.class.getDeclaredMethod("moveStuckEntities", Level.class, BlockPos.class, float.class, PistonMovingBlockEntity.class); mse.setAccessible(true);
    Field hurtF = FallingBlockEntity.class.getDeclaredField("hurtEntities"); hurtF.setAccessible(true);
    BufferedReader in = new BufferedReader(new FileReader(a[0]));
    try {
    Level L = null; Map<BlockPos, BlockState> blocks = null; Map<BlockPos, BlockEntity> bes = null; List<Entity> ents = null;
    FakeServerLevel SL = null; List<PistonMovingBlockEntity> pbe = new ArrayList<>(); List<BlockPos> dets = new ArrayList<>();
    Field fuelF = net.minecraft.world.entity.vehicle.minecart.MinecartFurnace.class.getDeclaredField("fuel"); fuelF.setAccessible(true);
    for (String line; (line = in.readLine()) != null; ) {
      String[] t = line.trim().split(" +");
      switch (t[0]) {
      case "S" -> {
        FakeLevel F = (FakeLevel) alloc(FakeLevel.class);
        F.blocks = new HashMap<>(); F.bes = new HashMap<>(); F.ents = new ArrayList<>(); F.time = 1; F.border = new WorldBorder();
        F.ds = (DamageSources) alloc(DamageSources.class);
        L = F; SL = null; blocks = F.blocks; bes = F.bes; ents = F.ents;
        pbe.clear(); dets.clear(); out.println(line);
      }
      case "L" -> {   /* minecart scenario: server fake level */
        SL = (FakeServerLevel) alloc(FakeServerLevel.class);
        SL.blocks = new HashMap<>(); SL.bes = new HashMap<>(); SL.ents = new ArrayList<>(); SL.time = 1; SL.border = new WorldBorder();
        SL.ds = (DamageSources) alloc(DamageSources.class); SL.secs = new TreeMap<>(); SL.secOf = new HashMap<>();
        SL.srv = fakeServer();
        SL.sb = new net.minecraft.server.ServerScoreboard(null);
        /* Core_tnt: no random generator emulation in the C engine: nextDouble() := 0 (PrimedTnt ignition momentum); other draws as before */
        SL.rnd = new net.minecraft.world.level.levelgen.LegacyRandomSource(1L) { @Override public double nextDouble() { return 0.0; } };
        L = SL; blocks = SL.blocks; bes = SL.bes; ents = SL.ents;
      }
      case "B" -> {
        BlockPos p = new BlockPos(Integer.parseInt(t[1]), Integer.parseInt(t[2]), Integer.parseInt(t[3]));
        blocks.put(p, STATES.get(t[4]));
        if (STATES.get(t[4]).is(Blocks.DETECTOR_RAIL)) dets.add(p);
      }
      case "P" -> {
        BlockPos p = new BlockPos(Integer.parseInt(t[1]), Integer.parseInt(t[2]), Integer.parseInt(t[3]));
        Direction dir = Direction.from3DDataValue(Integer.parseInt(t[5]));
        BlockState mp = Blocks.MOVING_PISTON.defaultBlockState().setValue(MovingPistonBlock.FACING, dir);
        PistonMovingBlockEntity be = new PistonMovingBlockEntity(p, mp, STATES.get(t[4]), dir, t[6].equals("1"), t[7].equals("1"));
        float pr = Integer.parseInt(t[8]) * 0.5F; progress.setFloat(be, pr); progressO.setFloat(be, pr);
        blocks.put(p, mp); bes.put(p, be); pbe.add(be);
      }
      case "N" -> {   /* Core_tnt: PrimedTnt with explicit state */
        net.minecraft.world.entity.item.PrimedTnt e = new net.minecraft.world.entity.item.PrimedTnt(net.minecraft.world.entity.EntityTypes.TNT, L);
        e.setPos(hx(t[1]), hx(t[2]), hx(t[3])); e.setDeltaMovement(hx(t[4]), hx(t[5]), hx(t[6])); e.setFuse(Integer.parseInt(t[7]));
        e.xo = e.getX(); e.yo = e.getY(); e.zo = e.getZ();
        ents.add(e); if (SL != null) SL.track(e);
      }
      case "Q" -> {   /* Core_tnt: TntBlock.prime's constructor call (random from SL.rnd: nextDouble = 0) */
        BlockPos p = new BlockPos(Integer.parseInt(t[1]), Integer.parseInt(t[2]), Integer.parseInt(t[3]));
        net.minecraft.world.entity.item.PrimedTnt e = new net.minecraft.world.entity.item.PrimedTnt(L, p.getX() + 0.5, p.getY(), p.getZ() + 0.5, null);
        ents.add(e); if (SL != null) SL.track(e);
      }
      case "E" -> {
        FallingBlockEntity e = fctor.newInstance(L, hx(t[1]), hx(t[2]), hx(t[3]), STATES.get(t[7]));
        e.setDeltaMovement(hx(t[4]), hx(t[5]), hx(t[6]));
        if (STATES.get(t[7]).is(Blocks.ANVIL)) e.setHurtsEntities(2.0F, 40);
        ents.add(e); if (SL != null) SL.track(e);
      }
      case "C" -> {   /* C type x y z vx vy vz yRotBits flipped onGround enabled fuel px py pz slots */
        net.minecraft.world.entity.vehicle.minecart.AbstractMinecart m = switch (t[1]) {
          case "minecart" -> new net.minecraft.world.entity.vehicle.minecart.Minecart(net.minecraft.world.entity.EntityTypes.MINECART, L);
          case "chest_minecart" -> new net.minecraft.world.entity.vehicle.minecart.MinecartChest(net.minecraft.world.entity.EntityTypes.CHEST_MINECART, L);
          case "hopper_minecart" -> new net.minecraft.world.entity.vehicle.minecart.MinecartHopper(net.minecraft.world.entity.EntityTypes.HOPPER_MINECART, L);
          default -> new net.minecraft.world.entity.vehicle.minecart.MinecartFurnace(net.minecraft.world.entity.EntityTypes.FURNACE_MINECART, L);
        };
        m.setInitialPos(hx(t[2]), hx(t[3]), hx(t[4]));
        m.setDeltaMovement(hx(t[5]), hx(t[6]), hx(t[7]));
        m.setYRot(Float.intBitsToFloat((int) Long.parseLong(t[8], 16)));
        m.setFlipped(t[9].equals("1")); m.setOnGround(t[10].equals("1"));
        if (m instanceof net.minecraft.world.entity.vehicle.minecart.MinecartHopper h) h.setEnabled(t[11].equals("1"));
        if (m instanceof net.minecraft.world.entity.vehicle.minecart.MinecartFurnace fu) { fuelF.setInt(fu, Integer.parseInt(t[12])); fu.push = new Vec3(hx(t[13]), hx(t[14]), hx(t[15])); }
        if (!t[16].equals("-")) {
          String[] sl = t[16].split(",", -1);
          for (int i = 0; i < sl.length; i++) if (!sl[i].isEmpty()) {
            String[] ic = sl[i].split("\\*");
            ((net.minecraft.world.Container) m).setItem(i, new net.minecraft.world.item.ItemStack(itemOf(ic[0]), Integer.parseInt(ic[1])));
          }
        }
        ents.add(m); if (SL != null) SL.track(m);
      }
      case "T" -> {   /* entity ticks; on the server fake level these are the full real ticks (minecarts) */
        int k = Integer.parseInt(t[1]);
        for (int it = 0; it < k; it++) {
          if (SL != null) SL.time++; else ((FakeLevel) L).time++;
          for (Entity e : new ArrayList<>(ents)) if (!e.isRemoved()) { e.commonTick(); e.tick(); }
          out.println("t " + it); dumpAll(out, ents, blocks, dets);
        }
      }
      case "K" -> {
        if (SL != null) SL.time++; else ((FakeLevel) L).time++;
        for (PistonMovingBlockEntity be : pbe) {
          float pr = progress.getFloat(be);
          if (pr >= 1.0F) continue;
          float np = pr + 0.5F;
          mce.invoke(null, L, be.getBlockPos(), np, be);
          mse.invoke(null, L, be.getBlockPos(), np, be);
          progress.setFloat(be, np >= 1.0F ? 1.0F : np);
        }
        out.println("k"); dumpAll(out, ents, blocks, dets);
      }
      default -> { }
      }
    }
    } catch (Throwable x) { out.flush(); x.printStackTrace(); System.exit(3); }
    out.flush();
  }
}
