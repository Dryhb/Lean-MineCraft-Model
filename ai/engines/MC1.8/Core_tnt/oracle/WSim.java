// WSim: FULL-WORLD ORACLE for MC1.8/Core_tnt. Runs the REAL vanilla 1.8.9 server code (jar remapped to MCP names, see run.sh) on a
// WorldServer subclass: fake (Unsafe-allocated) DedicatedServer + ServerConfigurationManager with no players, chunks generated empty
// on demand by an own IChunkProvider, no chunk saving. Game rules: doTileDrops / doEntityDrops = false (drops ignored),
// randomTickSpeed = 0, doMobSpawning = false. World.rand is a ZeroRandom (every draw 0) = the model's "random = 0" policy.
// Tick = the game-relevant phases of one server tick in 1.8.9 order: MinecraftServer.updateTimeLightAndEntities [MinecraftServer:545-613]
// calls, per world, WorldServer.tick() [WorldServer:156-202] then WorldServer.updateEntities() [WorldServer:443-453]. Of tick() we run:
// worldTotalTime + 1 [WorldServer:184], tickUpdates(false) [WorldServer:190], (updateBlocks [WorldServer:192]: no players -> no chunk is
// random-ticked, skipped), sendQueuedBlockEvents [WorldServer:201]; then updateEntities. Not run (no effect on the model): weather,
// mob spawner (doMobSpawning false), chunk unloading (nothing queued), sleeping, village / siege / portal housekeeping, entity tracker.
// WorldServer.updateEntities stops ticking entities after 1200 gt without players (updateEntityTick++ >= 1200) [WorldServer:444-448];
// "always ticking" assumption: resetUpdateEntityTick() before it, as the 1.12 oracle does.
//
// Usage: WSim start.txt trigger.txt maxTicks   -> canonical trace on stdout (see dump()).   WSim --batch list.txt
// start.txt lines: `x y z <block id without minecraft:> [prop=value ...]` (1.8.9 state properties; noteblock: note=N powered=0|1
// = TileEntityNote fields) and `entity ...` lines (see addEntity). trigger.txt: poke x y z <block> [props] | pulse x y z |
// update x y z (notifyBlockOfStateChange from air) | noauto.  (1.12's `fire` = observer trigger: dropped, no observers in 1.8.)
// Blocks of 1.12 that do not exist in 1.8.9 (observer, cyan_glazed_terracotta, honey_block ...) are rejected with an error.
import java.io.*; import java.lang.reflect.*; import java.util.*;
import net.minecraft.block.*; import net.minecraft.block.properties.IProperty; import net.minecraft.block.state.IBlockState;
import net.minecraft.entity.Entity; import net.minecraft.init.*; import net.minecraft.profiler.Profiler;
import net.minecraft.server.dedicated.*; import net.minecraft.server.management.ServerConfigurationManager; import net.minecraft.tileentity.*;
import net.minecraft.util.BlockPos; import net.minecraft.util.AxisAlignedBB; import net.minecraft.util.ResourceLocation; import net.minecraft.world.*;
import net.minecraft.world.biome.BiomeGenBase; import net.minecraft.world.chunk.Chunk; import net.minecraft.world.chunk.storage.*;
import net.minecraft.world.chunk.IChunkProvider; import net.minecraft.world.gen.ChunkProviderServer; import net.minecraft.world.storage.WorldInfo;
import net.minecraft.entity.EnumCreatureType; import net.minecraft.util.IProgressUpdate;
import sun.misc.Unsafe;

public class WSim {
  static Unsafe U;
  static { try { Field f = Unsafe.class.getDeclaredField("theUnsafe"); f.setAccessible(true); U = (Unsafe) f.get(null); } catch (Exception e) { throw new RuntimeException(e); } }
  static void set(Object o, Class<?> c, String name, Object v) throws Exception {
    Field f = c.getDeclaredField(name); f.setAccessible(true);
    if (Modifier.isFinal(f.getModifiers())) U.putObject(o, U.objectFieldOffset(f), v); else f.set(o, v);
  }
  static Object getf(Object o, Class<?> c, String name) throws Exception { Field f = c.getDeclaredField(name); f.setAccessible(true); return f.get(o); }

  public static class ZeroRandom extends Random {
    protected int next(int bits) { return 0; }
    public double nextGaussian() { return 0.0; }
  }
  static class EmptyGen implements IChunkProvider {
    final World w; EmptyGen(World w) { this.w = w; }
    public boolean chunkExists(int x, int z) { return true; }
    public Chunk provideChunk(int x, int z) { Chunk c = new Chunk(w, x, z); c.generateSkylightMap(); return c; }
    public Chunk provideChunk(BlockPos p) { return provideChunk(p.getX() >> 4, p.getZ() >> 4); }
    public void populate(IChunkProvider p, int x, int z) {}
    public boolean populateChunk(IChunkProvider p, Chunk c, int x, int z) { return false; }
    public boolean saveChunks(boolean b, IProgressUpdate u) { return true; }
    public boolean unloadQueuedChunks() { return false; }
    public boolean canSave() { return false; }
    public String makeString() { return "EmptyGen"; }
    public List<BiomeGenBase.SpawnListEntry> getPossibleCreatures(EnumCreatureType t, BlockPos p) { return Collections.emptyList(); }
    public BlockPos getStrongholdGen(World w, String s, BlockPos p) { return null; }
    public int getLoadedChunkCount() { return 0; }
    public void recreateStructures(Chunk c, int x, int z) {}
    public void saveExtraData() {}
  }
  static class NoLoader implements IChunkLoader {
    public Chunk loadChunk(World w, int x, int z) { return null; }
    public void saveChunk(World w, Chunk c) {}
    public void saveExtraChunkData(World w, Chunk c) {}
    public void chunkTick() {}
    public void saveExtraData() {}
  }
  public static class FWorld extends WorldServer {
    public FWorld(DedicatedServer s, WorldInfo info) { super(s, null, info, 0, new Profiler()); }
    protected IChunkProvider createChunkProvider() { return new ChunkProviderServer(this, new NoLoader(), new EmptyGen(this)); }
  }

  // forces the EntityTNTPrimed ignition angle to 0 for TNT primed by blocks. [H] 1.8.9 EntityTNTPrimed(World,x,y,z,igniter) draws
  // `Math.random() * PI * 2` [EntityTNTPrimed:22-26] (not World.rand): cannot be seeded. The listener fires from World.spawnEntityInWorld
  // [World:889] right after the constructor and rewrites motionX/Z with angle 0 (same formula, float arithmetic).
  public static class TntAngle implements IWorldAccess {
    public void onEntityAdded(Entity e) { if (FORCE_TNT && e instanceof net.minecraft.entity.item.EntityTNTPrimed) {
      float f = 0F; e.motionX = (double)(-((float)Math.sin((double)f)) * 0.02F); e.motionZ = (double)(-((float)Math.cos((double)f)) * 0.02F); } }
    public void markBlockForUpdate(BlockPos p) {}
    public void notifyLightSet(BlockPos p) {}
    public void markBlockRangeForRenderUpdate(int a, int b, int c, int d, int e, int f) {}
    public void playSound(String s, double x, double y, double z, float v, float q) {}
    public void playSoundToNearExcept(net.minecraft.entity.player.EntityPlayer p, String s, double x, double y, double z, float v, float q) {}
    public void spawnParticle(int id, boolean b, double x, double y, double z, double a, double c, double d, int... p) {}
    public void onEntityRemoved(Entity e) {}
    public void playRecord(String s, BlockPos p) {}
    public void broadcastSound(int id, BlockPos p, int d) {}
    public void playAuxSFX(net.minecraft.entity.player.EntityPlayer pl, int t, BlockPos p, int d) {}
    public void sendBlockBreakProgress(int id, BlockPos p, int pr) {}
  }
  static FWorld W; static Method SEND_EVENTS, SET_BOUNDS;
  static Map<Block, float[]> INIT_BOUNDS = new IdentityHashMap<>();
  static void resetBlockBounds() throws Exception {
    if (INIT_BOUNDS.isEmpty()) {
      SET_BOUNDS = Block.class.getDeclaredMethod("setBlockBounds", float.class, float.class, float.class, float.class, float.class, float.class);
      SET_BOUNDS.setAccessible(true);
      for (Object o : Block.blockRegistry) { Block b = (Block) o;
        INIT_BOUNDS.put(b, new float[]{(float) b.getBlockBoundsMinX(), (float) b.getBlockBoundsMinY(), (float) b.getBlockBoundsMinZ(),
                                       (float) b.getBlockBoundsMaxX(), (float) b.getBlockBoundsMaxY(), (float) b.getBlockBoundsMaxZ()}); }
    } else {
      for (Map.Entry<Block, float[]> e : INIT_BOUNDS.entrySet()) { float[] v = e.getValue(); SET_BOUNDS.invoke(e.getKey(), v[0], v[1], v[2], v[3], v[4], v[5]); }
    }
  }
  static FWorld newWorld() throws Exception {
    resetBlockBounds();
    DedicatedServer s = (DedicatedServer) U.allocateInstance(DedicatedServer.class);
    PropertyManager pm = (PropertyManager) U.allocateInstance(PropertyManager.class);
    Properties pr = new Properties(); pr.setProperty("max-world-size", "29999984");
    set(pm, PropertyManager.class, "serverProperties", pr); set(s, DedicatedServer.class, "settings", pm);
    ServerConfigurationManager pl = (ServerConfigurationManager) U.allocateInstance(DedicatedPlayerList.class);
    set(pl, ServerConfigurationManager.class, "playerEntityList", new ArrayList<>());
    set(pl, ServerConfigurationManager.class, "viewDistance", 10);
    set(s, net.minecraft.server.MinecraftServer.class, "serverConfigManager", pl);
    WorldSettings ws = new WorldSettings(0L, WorldSettings.GameType.CREATIVE, false, false, WorldType.FLAT);
    WorldInfo info = new WorldInfo(ws, "oracle");
    GameRules g = info.getGameRulesInstance();
    g.setOrCreateGameRule("doTileDrops", "false"); g.setOrCreateGameRule("doEntityDrops", "false");
    g.setOrCreateGameRule("randomTickSpeed", "0"); g.setOrCreateGameRule("doMobSpawning", "false");
    FWorld w = new FWorld(s, info);
    set(w, World.class, "rand", new ZeroRandom());
    FORCE_TNT = false;
    w.addWorldAccess(new TntAngle());
    SEND_EVENTS = WorldServer.class.getDeclaredMethod("sendQueuedBlockEvents"); SEND_EVENTS.setAccessible(true);
    return w;
  }
  // one server tick (see the header for the cited 1.8.9 lines)
  static void serverTick() throws Exception {
    W.getWorldInfo().setWorldTotalTime(W.getWorldInfo().getWorldTotalTime() + 1L);   // [WorldServer:184]
    W.tickUpdates(false);                                                             // [WorldServer:190]
    SEND_EVENTS.invoke(W);                                                            // [WorldServer:201]
    W.resetUpdateEntityTick();                                                        // "always ticking" [WorldServer:455-457]
    W.updateEntities();                                                               // [MinecraftServer:585]
  }

  // ---- parsing
  static IBlockState parseState(String[] t, int k0, Map<String, String> extra) {
    String nm = t[k0];
    if (nm.equals("observer") || nm.equals("cyan_glazed_terracotta") || nm.equals("honey_block") || nm.contains("coral") || nm.contains("glazed_terracotta"))
      throw new RuntimeException("block " + nm + " does not exist in 1.8.9");
    Block b = (nm.isEmpty() || Character.isDigit(nm.charAt(0))) ? null : Block.getBlockFromName(nm);
    if (b == null || (b == Blocks.air && !nm.equals("air"))) throw new RuntimeException("unknown block in 1.8.9: " + nm);
    IBlockState st = b.getDefaultState();
    for (int k = k0 + 1; k < t.length; k++) {
      int e = t[k].indexOf('='); String key = t[k].substring(0, e), val = t[k].substring(e + 1);
      IProperty p = null;
      for (Object q : st.getPropertyNames()) if (((IProperty) q).getName().equals(key)) p = (IProperty) q;
      if (p == null) { extra.put(key, val); continue; }
      st = withProp(st, p, val);
    }
    return st;
  }
  @SuppressWarnings({"unchecked", "rawtypes"})
  static IBlockState withProp(IBlockState st, IProperty p, String val) {
    for (Object v : p.getAllowedValues()) if (p.getName((Comparable) v).equals(val)) return st.withProperty(p, (Comparable) v);   // 1.8 IProperty has no parseValue
    throw new RuntimeException("bad value " + val + " for " + p.getName());
  }
  // silent write (= the C engine's writeCell / Lean St.ofList): no updates, no onBlockAdded; TileEntityNote created for note blocks
  static void silentSet(BlockPos p, IBlockState st, Map<String, String> extra) {
    Chunk c = W.getChunkFromBlockCoords(p);
    net.minecraft.world.chunk.storage.ExtendedBlockStorage[] a = c.getBlockStorageArray();
    int y = p.getY() >> 4;
    if (a[y] == null) a[y] = new net.minecraft.world.chunk.storage.ExtendedBlockStorage(y << 4, true);
    a[y].set(p.getX() & 15, p.getY() & 15, p.getZ() & 15, st);
    if (st.getBlock() == Blocks.noteblock) {
      TileEntityNote te = new TileEntityNote();
      te.note = (byte) Integer.parseInt(extra.getOrDefault("note", "0"));
      te.previousRedstoneState = "1".equals(extra.get("powered"));
      W.setTileEntity(p, te);
    }
  }

  // ---- canonical dump (the C driver prints the same text): blocks in the box sorted by (y, z, x), then tile entities,
  // pending scheduled ticks in execution order, entities in loadedEntityList order
  static int[] LO = new int[3], HI = new int[3];
  @SuppressWarnings("unchecked")
  static String dump(int t) throws Exception {
    StringBuilder o = new StringBuilder("T " + t + "\n");
    for (int y = LO[1]; y <= HI[1]; y++) for (int z = LO[2]; z <= HI[2]; z++) for (int x = LO[0]; x <= HI[0]; x++) {
      BlockPos p = new BlockPos(x, y, z); IBlockState st = W.getBlockState(p);
      TileEntity te = W.getChunkFromBlockCoords(p).getTileEntityMap().get(p);   // raw map: getTileEntity would purge / create TEs
      if (st.getBlock() == Blocks.air && te == null) continue;
      o.append("B ").append(x).append(' ').append(y).append(' ').append(z).append(' ').append(stateStr(st));
      if (te != null) o.append(" | ").append(teStr(te));
      o.append('\n');
    }
    for (TileEntity te : W.tickableTileEntities) o.append("L ").append(te.getPos().getX()).append(' ').append(te.getPos().getY()).append(' ').append(te.getPos().getZ()).append(' ').append(teStr(te)).append('\n');
    for (NextTickListEntry k : (Set<NextTickListEntry>) getf(W, WorldServer.class, "pendingTickListEntriesTreeSet")) o.append("K ").append(k.position.getX()).append(' ').append(k.position.getY()).append(' ').append(k.position.getZ()).append(' ')
      .append(Block.blockRegistry.getNameForObject(k.getBlock()).getResourcePath()).append(' ').append(k.scheduledTime).append(' ').append(k.priority).append('\n');
    for (Object e : W.loadedEntityList) o.append("E ").append(entStr((Entity) e)).append('\n');
    return o.toString();
  }
  static String teStr(TileEntity te) throws Exception {
    String inv = te.isInvalid() ? " inv" : "";
    if (te instanceof TileEntityNote) { TileEntityNote n = (TileEntityNote) te; return "note " + n.note + " " + (n.previousRedstoneState ? 1 : 0) + inv; }
    TileEntityPiston m = (TileEntityPiston) te;
    return "piston " + stateStr(m.getPistonState()) + " dir=" + m.getFacing().getName() + " ext=" + (m.isExtending() ? 1 : 0) + " src=" + (((Boolean) getf(m, TileEntityPiston.class, "shouldHeadBeRendered")) ? 1 : 0)
      + " prog=" + hexf(fget(m, "progress")) + " last=" + hexf(fget(m, "lastProgress")) + (te.getWorld() != null ? "" : " noworld") + inv;
  }
  static float fget(Object o, String n) { try { return (Float) getf(o, TileEntityPiston.class, n); } catch (Exception e) { throw new RuntimeException(e); } }
  static String hexf(float f) { return Integer.toHexString(Float.floatToRawIntBits(f)); }
  static String hexd(double d) { return Long.toHexString(Double.doubleToRawLongBits(d)); }
  static String stateStr(IBlockState st) {
    StringBuilder o = new StringBuilder(Block.blockRegistry.getNameForObject(st.getBlock()).getResourcePath());
    for (Object q : st.getPropertyNames()) { IProperty p = (IProperty) q; o.append(' ').append(p.getName()).append('=').append(name(p, st)); }
    return o.toString();
  }
  @SuppressWarnings({"unchecked", "rawtypes"})
  static String name(IProperty p, IBlockState st) { return p.getName(st.getValue(p)); }
  static String entStr(Entity e) throws Exception {
    String r = e.getClass().getSimpleName() + " " + hexd(e.posX) + " " + hexd(e.posY) + " " + hexd(e.posZ) + " " + hexd(e.motionX) + " " + hexd(e.motionY) + " " + hexd(e.motionZ) + " " + (e.onGround ? 1 : 0) + " " + Float.floatToRawIntBits(e.fallDistance);
    if (e instanceof net.minecraft.entity.item.EntityFallingBlock) { net.minecraft.entity.item.EntityFallingBlock f = (net.minecraft.entity.item.EntityFallingBlock) e;
      return r + " | " + stateStr(f.getBlock()) + " time=" + f.fallTime; }
    if (!(e instanceof net.minecraft.entity.item.EntityMinecart) && !(e instanceof net.minecraft.entity.item.EntityTNTPrimed)) return r + " | " + e;
    if (e instanceof net.minecraft.entity.item.EntityTNTPrimed) return r + " | fuse=" + ((net.minecraft.entity.item.EntityTNTPrimed) e).fuse;
    net.minecraft.entity.item.EntityMinecart c = (net.minecraft.entity.item.EntityMinecart) e;
    r += " | yaw=" + Integer.toHexString(Float.floatToRawIntBits(c.rotationYaw)) + " rev=" + ((Boolean) getf(c, net.minecraft.entity.item.EntityMinecart.class, "isInReverse") ? 1 : 0);
    if (c instanceof net.minecraft.entity.item.EntityMinecartFurnace) r += " fuel=" + getf(c, c.getClass(), "fuel") + " push=" + hexd((Double) getf(c, c.getClass(), "pushX")) + "," + hexd((Double) getf(c, c.getClass(), "pushZ"));
    if (c instanceof net.minecraft.entity.item.EntityMinecartHopper) r += " en=" + ((Boolean) getf(c, c.getClass(), "isBlocked") ? 1 : 0) + " tick=" + getf(c, c.getClass(), "transferTicker");
    if (c instanceof net.minecraft.entity.item.EntityMinecartContainer) { net.minecraft.entity.item.EntityMinecartContainer k = (net.minecraft.entity.item.EntityMinecartContainer) c; r += " slots=";
      for (int j = 0; j < k.getSizeInventory(); j++) { if (j > 0) r += ","; net.minecraft.item.ItemStack it = k.getStackInSlot(j); if (it != null) r += net.minecraft.item.Item.itemRegistry.getNameForObject(it.getItem()).getResourcePath() + "*" + it.stackSize; } }
    return r;
  }
  static boolean FORCE_TNT = false;
  static void addEntity(String[] t) throws Exception {   // entity <type> x y z mx my mz [k=v ...] (same construction as the C driver)
    double x = Double.parseDouble(t[2]), y = Double.parseDouble(t[3]), z = Double.parseDouble(t[4]);
    Map<String, String> kv = new HashMap<>(); for (int k = 8; k < t.length; k++) { int i = t[k].indexOf('='); kv.put(t[k].substring(0, i), t[k].substring(i + 1)); }
    Entity e;
    switch (t[1]) {
      case "falling_block": { net.minecraft.entity.item.EntityFallingBlock f = new net.minecraft.entity.item.EntityFallingBlock(W, x, y, z, parseState(new String[]{kv.getOrDefault("block", "sand")}, 0, new HashMap<>()));
        f.fallTime = Integer.parseInt(kv.getOrDefault("time", "1")); if (f.getBlock().getBlock() == Blocks.anvil) f.setHurtEntities(true); e = f; break; }
      case "tnt": { net.minecraft.entity.item.EntityTNTPrimed n = new net.minecraft.entity.item.EntityTNTPrimed(W, x, y, z, null); n.fuse = Integer.parseInt(kv.getOrDefault("fuse", "80")); e = n; break; }
      default: {
        net.minecraft.entity.item.EntityMinecart.EnumMinecartType ty = t[1].equals("minecart") ? net.minecraft.entity.item.EntityMinecart.EnumMinecartType.RIDEABLE : t[1].equals("chest_minecart") ? net.minecraft.entity.item.EntityMinecart.EnumMinecartType.CHEST
          : t[1].equals("hopper_minecart") ? net.minecraft.entity.item.EntityMinecart.EnumMinecartType.HOPPER : net.minecraft.entity.item.EntityMinecart.EnumMinecartType.FURNACE;
        net.minecraft.entity.item.EntityMinecart c = net.minecraft.entity.item.EntityMinecart.getMinecart(W, x, y, z, ty);
        c.rotationYaw = Float.parseFloat(kv.getOrDefault("yaw", "0"));
        set(c, net.minecraft.entity.item.EntityMinecart.class, "isInReverse", "1".equals(kv.get("reverse")));
        if (c instanceof net.minecraft.entity.item.EntityMinecartFurnace) { set(c, c.getClass(), "fuel", Integer.parseInt(kv.getOrDefault("fuel", "0")));
          set(c, c.getClass(), "pushX", Double.parseDouble(kv.getOrDefault("pushx", "0"))); set(c, c.getClass(), "pushZ", Double.parseDouble(kv.getOrDefault("pushz", "0"))); }
        if (c instanceof net.minecraft.entity.item.EntityMinecartHopper) set(c, c.getClass(), "isBlocked", !"0".equals(kv.getOrDefault("enabled", "1")));
        if (c instanceof net.minecraft.entity.item.EntityMinecartContainer && kv.containsKey("slots")) {
          String[] sl = kv.get("slots").split(",", -1);
          for (int j = 0; j < sl.length; j++) if (sl[j].contains("*")) { String[] q = sl[j].split("\\*");
            ((net.minecraft.entity.item.EntityMinecartContainer) c).setInventorySlotContents(j, new net.minecraft.item.ItemStack(net.minecraft.item.Item.getByNameOrId(q[0]), Integer.parseInt(q[1]))); }
        }
        e = c;
      }
    }
    e.motionX = Double.parseDouble(t[5]); e.motionY = Double.parseDouble(t[6]); e.motionZ = Double.parseDouble(t[7]);
    if (!W.spawnEntityInWorld(e)) throw new RuntimeException("entity not spawned (chunk unloaded?)");
  }

  public static void main(String[] a) throws Exception {
    PrintStream out = System.out; Bootstrap.register(); System.setOut(out);
    if (a[0].equals("--batch")) {   // each line: start trigger maxTicks outFile
      for (String[] t : lines(a[1])) {
        String r;
        try { r = run(t[0], t[1], Integer.parseInt(t[2])); } catch (Throwable e) { r = "JAVA-ERROR " + e + "\n"; }
        java.nio.file.Files.write(new File(t[3]).toPath(), r.getBytes());
      }
      return;
    }
    out.print(run(a[0], a[1], Integer.parseInt(a[2])));
  }
  static String run(String sf, String tf, int m) throws Exception {
    List<String[]> start = lines(sf), trig = lines(tf);
    W = newWorld();
    int[] mn = {1 << 30, 1 << 30, 1 << 30}, mx = {-(1 << 30), -(1 << 30), -(1 << 30)};
    for (String[] t : start) if (!t[0].equals("entity")) for (int i = 0; i < 3; i++) { int v = Integer.parseInt(t[i]); mn[i] = Math.min(mn[i], v); mx[i] = Math.max(mx[i], v); }
    for (String[] t : trig) if (t.length >= 4) for (int i = 0; i < 3; i++) { int v = Integer.parseInt(t[i + 1]); mn[i] = Math.min(mn[i], v); mx[i] = Math.max(mx[i], v); }
    int R = Integer.getInteger("box", 16);
    for (int i = 0; i < 3; i++) { LO[i] = mn[i] - R; HI[i] = mx[i] + R; }
    for (int cx = (LO[0] >> 4) - 4; cx <= (HI[0] >> 4) + 4; cx++) for (int cz = (LO[2] >> 4) - 4; cz <= (HI[2] >> 4) + 4; cz++) W.getChunkProvider().provideChunk(cx, cz);
    for (String[] t : start) {
      if (t[0].equals("entity")) continue;
      Map<String, String> ex = new HashMap<>(); BlockPos p = new BlockPos(Integer.parseInt(t[0]), Integer.parseInt(t[1]), Integer.parseInt(t[2]));
      if (W.getBlockState(p).getBlock() == Blocks.air) silentSet(p, parseState(t, 3, ex), ex);   // first line wins
    }
    for (String[] t : start) if (t[0].equals("entity")) addEntity(t);
    FORCE_TNT = true;
    List<BlockPos> pulse = new ArrayList<>();
    for (String[] t : trig) {
      BlockPos p = t.length >= 4 ? new BlockPos(Integer.parseInt(t[1]), Integer.parseInt(t[2]), Integer.parseInt(t[3])) : null;
      switch (t[0]) {
        case "poke": { Map<String, String> ex = new HashMap<>(); W.setBlockState(p, parseState(t, 4, ex), 3); break; }
        case "pulse": W.setBlockState(p, Blocks.redstone_block.getDefaultState(), 3); pulse.add(p); break;
        case "fire": throw new RuntimeException("trigger fire (observer) does not exist in 1.8.9");
        case "update": W.notifyBlockOfStateChange(p, Blocks.air); break;
        case "noauto": break;
        default: throw new RuntimeException("bad trigger " + t[0]);
      }
    }
    StringBuilder o = new StringBuilder(dump(0));
    for (int t = 1; t <= m; t++) {
      serverTick();
      if (t == 1) for (BlockPos p : pulse) W.setBlockState(p, Blocks.air.getDefaultState(), 3);
      o.append(dump(t));
    }
    return o.toString();
  }
  static List<String[]> lines(String f) throws IOException {
    List<String[]> r = new ArrayList<>();
    for (String l : java.nio.file.Files.readAllLines(new File(f).toPath())) { l = l.trim(); if (l.isEmpty() || l.startsWith("#")) continue; r.add(l.split("\\s+")); }
    return r;
  }
}
