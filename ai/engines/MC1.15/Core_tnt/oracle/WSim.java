// WSim: FULL-WORLD ORACLE for MC1.15/Core_tnt. Runs the REAL vanilla 1.15.2 ServerLevel (remapped server jar, see run.sh) in a headless world:
//   * the ServerLevel constructor runs for real; its chunk source is the SHADOW class ServerChunkCache (shadow/): infinite world of
//     empty LevelChunks, every chunk entity-ticking / ticking (= "always ticking"), no light work, no saving, no generator.
//   * MinecraftServer = Unsafe-allocated DedicatedServer with an empty PlayerList (no players), as in MC1.12/WSim.
//   * Level.random = ZeroRandom (every draw 0; the model's "random = 0"). PrimedTnt(level,x,y,z,owner) draws
//     `level.random.nextDouble() * (float)(2 pi)` [PrimedTnt:34-35] = 0, so the ignition kick is (-sin 0 * 0.02, 0.2F, -cos 0 * 0.02)
//     with NO hook needed (1.12 needed one: it used Math.random()).
//   * game rules: doTileDrops/doEntityDrops/doMobSpawning/doDaylightCycle/doWeatherCycle = false, randomTickSpeed = 0.
// One tick = the REAL ServerLevel.tick(BooleanSupplier) [ServerLevel:206-410]:
//   world border, weather (rule off), sleep, tickTime (gameTime+1) :310, chunkSource.tick (shadow: no-op) :312,
//   tickPending: blockTicks.tick() then liquidTicks.tick() [ServerTickList:55-120, ServerLevel:313-316], raids, wandering trader (doMobSpawning off),
//   runBlockEvents :1158 (one drain loop), entities: globalEntities, then entitiesById iteration (insertion order) with tickNonPassenger
//   [ServerLevel:351-396], toAddAfterTick :398, tickBlockEntities (Level:448) :403.
//   "Always ticking": the idle counter ServerLevel.emptyTime (> 300 stops entity ticking [ServerLevel:339]) is reset to 0 before each tick.
// Usage: WSim start.txt trigger.txt maxTicks   (trace on stdout in the format of c/drv_cases.c `umcases`, see README_oracle.md)
//        WSim --batch file   (lines: start trigger maxTicks outFile)
import java.io.*; import java.lang.reflect.*; import java.util.*;
import net.minecraft.core.BlockPos; import net.minecraft.core.Direction; import net.minecraft.core.Registry;
import net.minecraft.resources.ResourceLocation;
import net.minecraft.server.Bootstrap; import net.minecraft.server.level.ServerLevel;
import net.minecraft.world.level.*; import net.minecraft.world.level.block.*; import net.minecraft.world.level.block.entity.*;
import net.minecraft.world.level.block.state.BlockState; import net.minecraft.world.level.block.state.properties.Property;
import net.minecraft.world.level.chunk.*; import net.minecraft.world.level.dimension.DimensionType; import net.minecraft.world.level.storage.LevelData;
import net.minecraft.world.level.block.piston.PistonMovingBlockEntity; import net.minecraft.world.entity.Entity; import net.minecraft.world.entity.item.*; import net.minecraft.world.entity.vehicle.*;
import net.minecraft.world.item.*; import net.minecraft.world.phys.Vec3;
import sun.misc.Unsafe;

public class WSim {
  static Unsafe U;
  static { try { Field f = Unsafe.class.getDeclaredField("theUnsafe"); f.setAccessible(true); U = (Unsafe) f.get(null); } catch (Exception e) { throw new RuntimeException(e); } }
  static Field field(Class<?> c, String name) throws Exception { for (Class<?> k = c; k != null; k = k.getSuperclass()) { try { Field f = k.getDeclaredField(name); f.setAccessible(true); return f; } catch (NoSuchFieldException e) {} } throw new NoSuchFieldException(name); }
  static void set(Object o, String name, Object v) throws Exception {
    Field f = field(o.getClass(), name);
    if (!Modifier.isFinal(f.getModifiers())) { f.set(o, v); return; }
    long off = U.objectFieldOffset(f);
    if (f.getType() == int.class) U.putInt(o, off, (Integer) v); else if (f.getType() == boolean.class) U.putBoolean(o, off, (Boolean) v);
    else if (f.getType() == double.class) U.putDouble(o, off, (Double) v); else U.putObject(o, off, v);
  }
  static Object getf(Object o, String name) throws Exception { return field(o.getClass(), name).get(o); }

  public static class ZeroRandom extends Random {
    protected int next(int bits) { return 0; }
    public double nextGaussian() { return 0.0; }
  }

  static ServerLevel W;
  static Field EMPTY_TIME, ENTITIES_BY_ID;

  /** ServerLevel via its real constructor; the chunk-source lambda builds the shadow ServerChunkCache */
  public static class FLevel extends ServerLevel {
    public FLevel(net.minecraft.server.MinecraftServer s, net.minecraft.world.level.storage.LevelStorage st, LevelData d) {
      super(s, Runnable::run, st, d, DimensionType.OVERWORLD, net.minecraft.util.profiling.InactiveProfiler.INACTIVE, null);
    }
  }

  static ServerLevel newWorld() throws Exception {
    Class<?> dsc = Class.forName("net.minecraft.server.dedicated.DedicatedServer");
    Object s = U.allocateInstance(dsc);
    Object props = U.allocateInstance(net.minecraft.server.dedicated.DedicatedServerProperties.class);
    set(props, "maxWorldSize", 29999984);
    Object settings = U.allocateInstance(net.minecraft.server.dedicated.DedicatedServerSettings.class);
    set(settings, "properties", props); set(s, "settings", settings);
    set(s, "gameType", GameType.CREATIVE);
    set(s, "animals", true); set(s, "npcs", true);
    set(s, "scoreboard", new net.minecraft.server.ServerScoreboard((net.minecraft.server.MinecraftServer) s));   // ServerLevel.onEntityRemoved [ServerLevel:948]
    // Unsafe allocation skips MinecraftServer's field initialisers: block drops (Block.dropResources -> getDrops) build a LootContext from
    // server.getLootTables(); with an EMPTY LootTables (no data pack loaded) every table is LootTable.EMPTY = no drops (doTileDrops is false anyway)
    set(s, "predicateManager", new net.minecraft.world.level.storage.loot.PredicateManager());
    set(s, "lootTables", new net.minecraft.world.level.storage.loot.LootTables((net.minecraft.world.level.storage.loot.PredicateManager) getf(s, "predicateManager")));
    Object pl = U.allocateInstance(net.minecraft.server.dedicated.DedicatedPlayerList.class);
    set(pl, "players", new ArrayList<>()); set(s, "playerList", pl);
    net.minecraft.world.level.storage.LevelStorage st = (net.minecraft.world.level.storage.LevelStorage) U.allocateInstance(net.minecraft.world.level.storage.LevelStorage.class);
    LevelData d = new LevelData(new LevelSettings(0L, GameType.CREATIVE, false, false, LevelType.FLAT), "oracle");
    GameRules g = d.getGameRules();
    g.getRule(GameRules.RULE_DOBLOCKDROPS).set(false, null); g.getRule(GameRules.RULE_DOENTITYDROPS).set(false, null);
    g.getRule(GameRules.RULE_DOMOBSPAWNING).set(false, null); g.getRule(GameRules.RULE_DAYLIGHT).set(false, null);
    g.getRule(GameRules.RULE_WEATHER_CYCLE).set(false, null); set(g.getRule(GameRules.RULE_RANDOMTICKING), "value", 0);
    ServerLevel w = new FLevel((net.minecraft.server.MinecraftServer) s, st, d);
    set(w, "random", new ZeroRandom());
    EMPTY_TIME = field(ServerLevel.class, "emptyTime"); ENTITIES_BY_ID = field(ServerLevel.class, "entitiesById");
    return w;
  }
  static void serverTick() throws Exception {
    EMPTY_TIME.setInt(W, 0);          // always ticking
    W.tick(() -> true);               // the real tick; the BooleanSupplier only limits chunk-source work (shadow: unused)
  }

  // ---- parsing (start.txt / trigger.txt syntax of the 26.3 `umcases`: `x y z block [prop=value ...]`; booleans are 0/1 (true/false also accepted))
  static BlockState parseState(String[] t, int k0) {
    // the C driver's input syntax: `piston sticky=0|1 facing= extended=`, `piston_head sticky= facing= short=` (26.3 names; in 1.15 they are the
    // blocks piston / sticky_piston and the property type=normal|sticky of piston_head)
    String name = t[k0]; boolean sticky = false;
    for (int k = k0 + 1; k < t.length; k++) if (t[k].equals("sticky=1") || t[k].equals("sticky=true")) sticky = true;
    if (name.equals("piston") && sticky) name = "sticky_piston";
    Block b = Registry.BLOCK.get(new ResourceLocation("minecraft", name));
    if (b == Blocks.AIR && !name.equals("air")) throw new RuntimeException("unknown block " + name);
    BlockState st = b.defaultBlockState();
    // "waterlogged is always false" (C5): 1.15 states default to waterlogged=true for coral fans
    for (Property<?> q : st.getProperties()) if (q.getName().equals("waterlogged")) st = withProp(st, q, "false", name);
    for (int k = k0 + 1; k < t.length; k++) {
      int e = t[k].indexOf('='); String key = t[k].substring(0, e), val = t[k].substring(e + 1);
      if (key.equals("sticky")) { if (b == Blocks.PISTON_HEAD) { key = "type"; val = sticky ? "sticky" : "normal"; } else continue; }
      Property<?> p = null;
      for (Property<?> q : st.getProperties()) if (q.getName().equals(key)) p = q;
      if (p == null) throw new RuntimeException("no property " + key + " on " + t[k0]);
      // 26.3 -> 1.15 state difference: wall sides none|low|tall (26.3) are booleans in 1.15: none -> false, low/tall -> true
      if (b instanceof WallBlock && !key.equals("up") && !key.equals("waterlogged")) val = val.equals("none") || val.equals("false") || val.equals("0") ? "false" : "true";
      if (p.getValueClass() == Boolean.class) val = val.equals("1") ? "true" : val.equals("0") ? "false" : val;
      st = withProp(st, p, val, t[k0]);
    }
    return st;
  }
  @SuppressWarnings({"unchecked", "rawtypes"})
  static BlockState withProp(BlockState st, Property p, String val, String blk) {
    Optional o = p.getValue(val);
    if (!o.isPresent()) throw new RuntimeException("bad value " + val + " for " + p.getName() + " of " + blk);
    return st.setValue(p, (Comparable) o.get());
  }
  // silent write (= the C engine's writeCell / Lean St.ofList): no updates, no onPlace, no block entity, no light
  static void silentSet(BlockPos p, BlockState st) {
    LevelChunk c = W.getChunkAt(p);
    LevelChunkSection[] a = c.getSections();
    int y = p.getY() >> 4;
    if (a[y] == LevelChunk.EMPTY_SECTION) a[y] = new LevelChunkSection(y << 4);
    a[y].setBlockState(p.getX() & 15, p.getY() & 15, p.getZ() & 15, st);
  }

  // ---- canonical dump (the C driver prints the same JSON for fields blocks/entities; "log" is always []; extras "bes", "ticks", "events" are oracle-only)
  static String stateStr(BlockState st) {   // Block name + properties sorted by name, "waterlogged" omitted (always false: C5), like bsStr
    StringBuilder o = new StringBuilder(Registry.BLOCK.getKey(st.getBlock()).getPath());
    List<Property<?>> ps = new ArrayList<>(st.getProperties()); ps.sort(Comparator.comparing(Property::getName));
    boolean first = true;
    for (Property<?> p : ps) { if (p.getName().equals("waterlogged")) continue; o.append(first ? '[' : ',').append(p.getName()).append('=').append(name(p, st)); first = false; }
    return first ? o.toString() : o.append(']').toString();
  }
  @SuppressWarnings({"unchecked", "rawtypes"})
  static String name(Property p, BlockState st) { return p.getName(st.getValue(p)); }
  static String dbl(double d) { return Double.isNaN(d) ? "\"NaN\"" : Double.isInfinite(d) ? "\"" + d + "\"" : Double.toString(d); }
  static String hexd(double d) { return Long.toHexString(Double.doubleToRawLongBits(d)); }

  static String dump(int t) throws Exception {
    StringBuilder o = new StringBuilder("{\"t\":" + t + ",\"oos\":null,\"blocks\":[");
    List<long[]> cells = new ArrayList<>(); List<BlockState> sts = new ArrayList<>();
    List<LevelChunk> chunks = new ArrayList<>(((net.minecraft.server.level.ServerChunkCache) W.getChunkSource()).allChunks());
    List<Object[]> bl = new ArrayList<>();
    for (LevelChunk c : chunks) {
      LevelChunkSection[] a = c.getSections();
      for (int sy = 0; sy < a.length; sy++) {
        if (a[sy] == LevelChunk.EMPTY_SECTION || a[sy].isEmpty()) continue;
        for (int y = 0; y < 16; y++) for (int z = 0; z < 16; z++) for (int x = 0; x < 16; x++) {
          BlockState st = a[sy].getBlockState(x, y, z);
          if (st.isAir()) continue;
          bl.add(new Object[]{c.getPos().x * 16 + x, sy * 16 + y, c.getPos().z * 16 + z, st});
        }
      }
    }
    bl.sort((p, q) -> { int r = Integer.compare((Integer) p[1], (Integer) q[1]); if (r != 0) return r; r = Integer.compare((Integer) p[2], (Integer) q[2]); return r != 0 ? r : Integer.compare((Integer) p[0], (Integer) q[0]); });
    boolean f = true;
    for (Object[] e : bl) { o.append(f ? "" : ",").append('[').append(e[0]).append(',').append(e[1]).append(',').append(e[2]).append(",\"").append(stateStr((BlockState) e[3])).append("\"]"); f = false; }
    o.append(']');
    @SuppressWarnings("unchecked") Map<Integer, Entity> em = (Map<Integer, Entity>) (Map<?, ?>) ENTITIES_BY_ID.get(W);
    List<Entity> es = new ArrayList<>(em.values()); es.sort(Comparator.comparingInt(Entity::getId));
    if (!es.isEmpty()) {
      o.append(",\"entities\":["); f = true;
      for (Entity e : es) { if (e.removed) continue; o.append(f ? "" : ",").append(entStr(e)); f = false; }
      o.append(']');
    }
    o.append(",\"log\":[]");
    // oracle-only extras: block entities (piston movers), pending block ticks (execution order), pending block events
    o.append(",\"bes\":["); f = true;
    List<BlockEntity> bes = new ArrayList<>();
    for (LevelChunk c : chunks) bes.addAll(c.getBlockEntities().values());
    bes.sort((p, q) -> { BlockPos a = p.getBlockPos(), b = q.getBlockPos(); int r = Integer.compare(a.getY(), b.getY()); if (r != 0) return r; r = Integer.compare(a.getZ(), b.getZ()); return r != 0 ? r : Integer.compare(a.getX(), b.getX()); });
    for (BlockEntity be : bes) {
      o.append(f ? "" : ",").append('[').append(be.getBlockPos().getX()).append(',').append(be.getBlockPos().getY()).append(',').append(be.getBlockPos().getZ());
      if (be instanceof PistonMovingBlockEntity) { PistonMovingBlockEntity m = (PistonMovingBlockEntity) be;
        o.append(",\"piston\",\"").append(stateStr(m.getMovedState())).append("\",\"").append(m.getDirection().getName()).append("\",").append(m.isExtending()).append(',').append(m.isSourcePiston())
          .append(",\"").append(Integer.toHexString(Float.floatToRawIntBits((Float) getf(m, "progress")))).append("\",\"").append(Integer.toHexString(Float.floatToRawIntBits((Float) getf(m, "progressO")))).append("\",").append(m.getLastTicked()); }
      else o.append(",\"").append(be.getClass().getSimpleName()).append('"');
      o.append(']'); f = false; }
    o.append("],\"ticks\":["); f = true;
    Object bt = getf(W, "blockTicks"); Set<?> tn = (Set<?>) getf(bt, "tickNextTickList");
    for (Object k : tn) { net.minecraft.world.level.TickNextTickData<?> d = (net.minecraft.world.level.TickNextTickData<?>) k;
      o.append(f ? "" : ",").append('[').append(d.pos.getX()).append(',').append(d.pos.getY()).append(',').append(d.pos.getZ()).append(",\"").append(Registry.BLOCK.getKey((Block) d.getType()).getPath()).append("\",").append(d.delay).append(',').append(d.priority.getValue()).append(']'); f = false; }
    o.append("],\"events\":").append(((Collection<?>) getf(W, "blockEvents")).size()).append("}");
    return o.append('\n').toString();
  }
  static String tf(boolean b) { return b ? "true" : "false"; }
  static String entStr(Entity e) throws Exception {
    String name = Registry.ENTITY_TYPE.getKey(e.getType()).getPath();
    if (e instanceof FallingBlockEntity) { FallingBlockEntity f = (FallingBlockEntity) e;
      return "[" + e.getId() + ",\"falling_block\"," + dbl(e.getX()) + "," + dbl(e.getY()) + "," + dbl(e.getZ()) + ",\"" + stateStr(f.getBlockState()) + "\","
        + dbl(e.getDeltaMovement().x) + "," + dbl(e.getDeltaMovement().y) + "," + dbl(e.getDeltaMovement().z) + "," + f.time + "," + tf(e.onGround) + "," + dbl(e.fallDistance) + "]"; }
    if (e instanceof PrimedTnt) { PrimedTnt t = (PrimedTnt) e;
      return "[" + e.getId() + ",\"primed_tnt\"," + dbl(e.getX()) + "," + dbl(e.getY()) + "," + dbl(e.getZ()) + "," + dbl(e.getDeltaMovement().x) + "," + dbl(e.getDeltaMovement().y) + "," + dbl(e.getDeltaMovement().z)
        + "," + tf(e.onGround) + "," + dbl(e.fallDistance) + "," + t.getLife() + "]"; }
    if (!(e instanceof AbstractMinecart)) return "[" + e.getId() + ",\"" + name + "\"," + dbl(e.getX()) + "," + dbl(e.getY()) + "," + dbl(e.getZ()) + "]";
    AbstractMinecart c = (AbstractMinecart) e;
    StringBuilder r = new StringBuilder("[" + e.getId() + ",\"" + name + "\"," + dbl(e.getX()) + "," + dbl(e.getY()) + "," + dbl(e.getZ()) + "," + dbl(e.getDeltaMovement().x) + "," + dbl(e.getDeltaMovement().y) + ","
      + dbl(e.getDeltaMovement().z) + "," + tf(e.onGround) + "," + dbl(e.fallDistance) + "," + dbl(e.yRot) + "," + tf((Boolean) getf(c, "flipped")) + ",{");
    if (c instanceof MinecartFurnace) { MinecartFurnace m = (MinecartFurnace) c; r.append("\"fuel\":").append(getf(m, "fuel")).append(",\"push\":[").append(dbl(m.xPush)).append(",0.0,").append(dbl(m.zPush)).append("]"); }
    if (c instanceof MinecartHopper) r.append("\"enabled\":").append(tf((Boolean) getf(c, "enabled"))).append(",");
    if (c instanceof net.minecraft.world.entity.vehicle.AbstractMinecartContainer) { net.minecraft.world.entity.vehicle.AbstractMinecartContainer k = (net.minecraft.world.entity.vehicle.AbstractMinecartContainer) c;
      r.append("\"signal\":").append(net.minecraft.world.inventory.AbstractContainerMenu.getRedstoneSignalFromContainer(k)).append(",\"slots\":\"");
      for (int j = 0; j < k.getContainerSize(); j++) { if (j > 0) r.append(","); ItemStack it = k.getItem(j); if (!it.isEmpty()) r.append(Registry.ITEM.getKey(it.getItem()).getPath()).append("*").append(it.getCount()); }
      r.append("\""); }
    return r.append("}]").toString();
  }

  // entity <type> x y z vx vy vz [k=v ...]   |   entity falling_block x y z <block [k=v..]> vx vy vz   |   entity primed_tnt x y z vx vy vz [fuse=N] [onground=0|1]
  static void addEntity(String[] t) throws Exception {
    double x = Double.parseDouble(t[2]), y = Double.parseDouble(t[3]), z = Double.parseDouble(t[4]);
    Entity e; int vi = 5;
    if (t[1].equals("falling_block")) {
      String[] bl = Arrays.copyOfRange(t, 5, t.length - 3); vi = t.length - 3;
      BlockState st = parseState(bl, 0);
      FallingBlockEntity f = new FallingBlockEntity(W, x, y, z, st);   // time = 0 after the constructor (the C driver: "time 0")
      if (st.getBlock() instanceof AnvilBlock) f.setHurtsEntities(true);
      e = f;
    } else {
      Map<String, String> kv = new HashMap<>(); for (int k = 8; k < t.length; k++) { int i = t[k].indexOf('='); kv.put(t[k].substring(0, i), t[k].substring(i + 1)); }
      if (t[1].equals("primed_tnt")) { PrimedTnt n = new PrimedTnt(W, x, y, z, null); n.setFuse(Integer.parseInt(kv.getOrDefault("fuse", "80"))); n.onGround = "1".equals(kv.get("onground")); e = n; }
      else {
        AbstractMinecart.Type ty = t[1].equals("minecart") ? AbstractMinecart.Type.RIDEABLE : t[1].equals("chest_minecart") ? AbstractMinecart.Type.CHEST
          : t[1].equals("hopper_minecart") ? AbstractMinecart.Type.HOPPER : t[1].equals("furnace_minecart") ? AbstractMinecart.Type.FURNACE : null;
        if (ty == null) throw new RuntimeException("unknown entity " + t[1]);
        AbstractMinecart c = AbstractMinecart.createMinecart(W, x, y, z, ty);
        c.yRot = Float.parseFloat(kv.getOrDefault("yrot", "0")); set(c, "flipped", "1".equals(kv.get("flipped"))); c.onGround = "1".equals(kv.get("onground"));
        if (c instanceof MinecartFurnace) { MinecartFurnace m = (MinecartFurnace) c; set(m, "fuel", Integer.parseInt(kv.getOrDefault("fuel", "0")));
          if (kv.containsKey("push")) { String[] q = kv.get("push").split(","); m.xPush = Double.parseDouble(q[0]); m.zPush = Double.parseDouble(q[1]); } }
        if (c instanceof MinecartHopper) set(c, "enabled", !"0".equals(kv.getOrDefault("enabled", "1")));
        if (c instanceof net.minecraft.world.entity.vehicle.AbstractMinecartContainer && kv.containsKey("slots")) {
          String[] sl = kv.get("slots").split(",", -1);
          for (int j = 0; j < sl.length; j++) if (sl[j].contains("*")) { String[] q = sl[j].split("\\*");
            ((net.minecraft.world.entity.vehicle.AbstractMinecartContainer) c).setItem(j, new ItemStack(Registry.ITEM.get(new ResourceLocation("minecraft", q[0])), Integer.parseInt(q[1]))); }
        }
        e = c;
      }
    }
    e.setDeltaMovement(Double.parseDouble(t[vi]), Double.parseDouble(t[vi + 1]), Double.parseDouble(t[vi + 2]));
    // the position given in the line is the position AFTER the constructor (the C driver: entSetPos(p)): FallingBlockEntity's constructor adds
    // (1 - 0.98F) / 2 to y [FallingBlockEntity:61], the other constructors do not; setPos again, old = p
    e.setPos(x, y, z); e.xo = x; e.yo = y; e.zo = z;
    W.addFreshEntity(e);
  }

  public static void main(String[] a) throws Exception {
    try { main2(a); } catch (Throwable e) { PrintStream er = new PrintStream(new FileOutputStream(FileDescriptor.err)); e.printStackTrace(er); er.flush(); System.exit(1); }
  }
  static void main2(String[] a) throws Exception {
    PrintStream out = System.out; Bootstrap.bootStrap(); System.setOut(out); bindTags();
    if (a[0].equals("--batch")) {   // each line: start trigger maxTicks outFile
      for (String[] t : lines(a[1])) {
        String r;
        try { r = runAll(t[0], t[1], Integer.parseInt(t[2])); } catch (Throwable e) { StringWriter sw = new StringWriter(); e.printStackTrace(new PrintWriter(sw)); r = "JAVA-ERROR " + sw + "\n"; }
        java.nio.file.Files.write(new File(t[3]).toPath(), r.getBytes());
      }
      return;
    }
    out.print(runAll(a[0], a[1], Integer.parseInt(a[2])));
    out.flush();
  }
  /** ORACLE FIX (2026-12-10): bind BlockTags (walls, leaves, rails, fences, ...) from the jar's data/minecraft/tags, as the real server does after a data-pack reload;
   *  without it every BlockTags.X.contains(..) is false (WallBlock.connectsTo, FenceGate in_wall, Block.isFaceSturdy leaves test, minecart rails). */
  static void bindTags() throws Exception {
    File jar = new File(net.minecraft.world.level.block.Block.class.getProtectionDomain().getCodeSource().getLocation().toURI());
    net.minecraft.server.packs.resources.SimpleReloadableResourceManager rm = new net.minecraft.server.packs.resources.SimpleReloadableResourceManager(net.minecraft.server.packs.PackType.SERVER_DATA, Thread.currentThread());
    rm.add(new net.minecraft.server.packs.FileResourcePack(jar));
    net.minecraft.tags.TagManager tm = new net.minecraft.tags.TagManager();
    net.minecraft.server.packs.resources.PreparableReloadListener.PreparationBarrier bar = new net.minecraft.server.packs.resources.PreparableReloadListener.PreparationBarrier() {
      public <T> java.util.concurrent.CompletableFuture<T> wait(T t) { return java.util.concurrent.CompletableFuture.completedFuture(t); } };
    tm.reload(bar, rm, net.minecraft.util.profiling.InactiveProfiler.INACTIVE, net.minecraft.util.profiling.InactiveProfiler.INACTIVE, Runnable::run, Runnable::run).get();
    for (net.minecraft.tags.Tag<net.minecraft.world.level.block.Block> t : java.util.Arrays.asList(net.minecraft.tags.BlockTags.WALLS, net.minecraft.tags.BlockTags.RAILS, net.minecraft.tags.BlockTags.LEAVES))
      if (t.getValues().isEmpty()) throw new IllegalStateException("oracle: block tag " + t.getId() + " empty after bindTags");
  }
  static List<int[]> I3 = new ArrayList<>();
  static String runAll(String sf, String tf, int m) throws Exception {
    List<String[]> start = lines(sf), trig = lines(tf);
    List<String[]> blocks = new ArrayList<>();
    for (String[] t : start) if (!t[0].equals("entity") && !t[3].equals("air")) blocks.add(t);
    boolean autoObs = true; boolean any = false;
    for (String[] t : trig) { if (t[0].equals("noauto")) autoObs = false; else any = true; }
    List<String[]> obs = new ArrayList<>();
    if (autoObs) for (String[] t : blocks) if (t[3].equals("observer")) obs.add(t);
    StringBuilder o = new StringBuilder();
    if (any || obs.isEmpty()) o.append(run("manual", start, trig, null, m));
    for (String[] t : obs) o.append(run("observer " + t[0] + " " + t[1] + " " + t[2], start, new ArrayList<String[]>(), new int[]{Integer.parseInt(t[0]), Integer.parseInt(t[1]), Integer.parseInt(t[2])}, m));
    return o.toString();
  }
  static String run(String label, List<String[]> start, List<String[]> trig, int[] fireObs, int m) throws Exception {
    W = newWorld();
    for (String[] t : start) {   // first line wins (St.ofList), air lines skipped
      if (t[0].equals("entity")) continue;
      BlockPos p = new BlockPos(Integer.parseInt(t[0]), Integer.parseInt(t[1]), Integer.parseInt(t[2]));
      if (t[3].equals("air")) continue;
      if (W.getBlockState(p).isAir()) silentSet(p, parseState(t, 3));
    }
    resetEntityIds();
    for (String[] t : start) if (t[0].equals("entity")) addEntity(t);
    List<BlockPos> pulse = new ArrayList<>(); List<BlockPos> fires = new ArrayList<>(), bumps = new ArrayList<>();
    if (fireObs != null) fires.add(new BlockPos(fireObs[0], fireObs[1], fireObs[2]));
    for (String[] t : trig) {   // order as the C driver: pokes/pulses first (file order), then fires, then bumps
      if (t[0].equals("poke")) W.setBlock(new BlockPos(Integer.parseInt(t[1]), Integer.parseInt(t[2]), Integer.parseInt(t[3])), parseState(t, 4), 3);
      else if (t[0].equals("pulse")) { BlockPos p = new BlockPos(Integer.parseInt(t[1]), Integer.parseInt(t[2]), Integer.parseInt(t[3])); W.setBlock(p, Blocks.REDSTONE_BLOCK.defaultBlockState(), 3); pulse.add(p); }
      else if (t[0].equals("fire")) fires.add(new BlockPos(Integer.parseInt(t[1]), Integer.parseInt(t[2]), Integer.parseInt(t[3])));
      else if (t[0].equals("update")) bumps.add(new BlockPos(Integer.parseInt(t[1]), Integer.parseInt(t[2]), Integer.parseInt(t[3])));
      else if (t[0].equals("noauto")) {}
      else throw new RuntimeException("bad trigger " + t[0]);
    }
    for (BlockPos p : fires) W.getBlockTicks().scheduleTick(p, Blocks.OBSERVER, 2);   // [TickList.scheduleTick delay 2, priority NORMAL]
    for (BlockPos p : bumps) W.neighborChanged(p, Blocks.AIR, p);
    StringBuilder o = new StringBuilder("RUN " + label + "\n").append(dump(0));
    for (int t = 1; t <= m; t++) {
      serverTick();
      if (t == 1) for (BlockPos p : pulse) W.setBlock(p, Blocks.AIR.defaultBlockState(), 3);
      o.append(dump(t));
    }
    return o.toString();
  }
  static void resetEntityIds() throws Exception {   // C ids = 1,2,... in creation order: start the Java counter at 0 after the world is built
    ((java.util.concurrent.atomic.AtomicInteger) getStatic(Entity.class, "ENTITY_COUNTER")).set(0);
  }
  static Object getStatic(Class<?> c, String n) throws Exception { return field(c, n).get(null); }
  static List<String[]> lines(String f) throws IOException {
    List<String[]> r = new ArrayList<>();
    for (String l : java.nio.file.Files.readAllLines(new File(f).toPath())) { l = l.trim(); if (l.isEmpty() || l.startsWith("#")) continue; r.add(l.split("\\s+")); }
    return r;
  }
}
