// WSim: FULL-WORLD ORACLE for MCB1.7.3/Core_rails. Runs the REAL Beta 1.7.3 World / Chunk / Block / Entity / TileEntity code (client jar
// remapped to MCP names, see run.sh; b1.7.3 has no server jar: singleplayer runs the client's World). Headless: World subclass FWorld with
// an own IChunkProvider that creates empty chunks on demand (every chunk "exists"), a Proxy ISaveHandler, no world accesses (no renderer,
// no sound), lighting calls turned into no-ops. World.rand is a ZeroRandom (every draw 0), item entities are dropped (= the model's
// "drops ignored"), Entity.rand of a minecart is a java.util.Random with a seed from the start file (the model implements the same LCG).
// Tick = one Minecraft.runTick of the client [Minecraft:1130-1142]: theWorld.updateEntities() FIRST, then theWorld.tick() whose game-relevant
// part is worldInfo time + 1 and TickUpdates(false) [World:1639-1682] (weather, spawner, chunk unloading, lighting, random block ticks
// (no player -> none) are not run: no effect on the model).
//
// Usage: WSim start.txt trigger.txt maxTicks   -> canonical trace on stdout.   WSim --batch list.txt   (`start trigger ticks outfile` per line)
// start.txt: `x y z <block> [meta=N]` | `entity <kind> x y z mx my mz [fuel=N pushx=D pushz=D seed=N]`   (kind: minecart, chest_minecart,
//   furnace_minecart, boat; position = EntityMinecart(world, x, y, z, type) / EntityBoat(world, x, y, z) constructor argument)
// trigger.txt: poke x y z <block> [meta=N] (setBlockAndMetadataWithNotify) | pulse x y z [meta=N] (lever, meta|8, removed with
//   setBlockWithNotify(0) after the first tick) | use x y z (Block.blockActivated: lever / trapdoor) | update x y z (onNeighborBlockChange
//   with neighbour id 0) | noauto
import java.io.*; import java.lang.reflect.*; import java.util.*;
import net.minecraft.src.*;

public class WSim {
  static final int[] IDS = {0, 1, 19, 20, 27, 28, 29, 33, 34, 36, 43, 44, 53, 66, 69, 85, 88, 89, 96};
  static final String[] NAMES = {"air", "stone", "sponge", "glass", "powered_rail", "detector_rail", "sticky_piston", "piston", "piston_head",
    "piston_extension", "double_stone_slab", "stone_slab", "wooden_stairs", "rail", "lever", "fence", "soul_sand", "glowstone", "trapdoor"};
  static String nameOf(int id) { for (int i = 0; i < IDS.length; i++) if (IDS[i] == id) return NAMES[i]; return "id" + id; }
  static int idOf(String n) { for (int i = 0; i < IDS.length; i++) if (NAMES[i].equals(n)) return IDS[i]; throw new RuntimeException("unsupported block " + n); }

  static Object getf(Object o, Class<?> c, String name) throws Exception { Field f = c.getDeclaredField(name); f.setAccessible(true); return f.get(o); }
  static void setf(Object o, Class<?> c, String name, Object v) throws Exception { Field f = c.getDeclaredField(name); f.setAccessible(true); f.set(o, v); }

  public static class ZeroRandom extends Random {
    protected int next(int bits) { return 0; }
    public double nextGaussian() { return 0.0; }
  }
  static final Map<Long, Chunk> CHUNKS = new HashMap<>();
  static class EmptyGen implements IChunkProvider {
    final World w; EmptyGen(World w) { this.w = w; }
    public boolean chunkExists(int x, int z) { return true; }
    public Chunk provideChunk(int x, int z) {
      long k = ((long) x << 32) ^ (z & 0xffffffffL);
      Chunk c = CHUNKS.get(k);
      if (c == null) { c = new Chunk(w, new byte[32768], x, z); c.isTerrainPopulated = true; CHUNKS.put(k, c); c.onChunkLoad(); }
      return c;
    }
    public Chunk prepareChunk(int x, int z) { return provideChunk(x, z); }
    public void populate(IChunkProvider p, int x, int z) {}
    public boolean saveChunks(boolean b, IProgressUpdate u) { return true; }
    public boolean unload100OldestChunks() { return false; }
    public boolean canSave() { return false; }
    public String makeString() { return "EmptyGen"; }
  }
  public static class FWorld extends World {
    public FWorld(ISaveHandler h, WorldProvider p) { super(h, "oracle", p, 0L); }
    protected IChunkProvider getChunkProvider() { return new EmptyGen(this); }
    public boolean entityJoinedWorld(Entity e) { if (e instanceof EntityItem) return false; return super.entityJoinedWorld(e); }   // drops ignored [H]
    public void scheduleLightingUpdate(EnumSkyBlock a, int b, int c, int d, int e, int f, int g) {}
    public void scheduleLightingUpdate_do(EnumSkyBlock a, int b, int c, int d, int e, int f, int g, boolean h) {}
  }
  static FWorld W;
  static Map<Block, double[]> INIT_BOUNDS = new IdentityHashMap<>();
  static void resetBlockBounds() {
    if (INIT_BOUNDS.isEmpty()) {
      for (Block b : Block.blocksList) if (b != null) INIT_BOUNDS.put(b, new double[]{b.minX, b.minY, b.minZ, b.maxX, b.maxY, b.maxZ});
    } else {
      for (Map.Entry<Block, double[]> e : INIT_BOUNDS.entrySet()) { double[] v = e.getValue(); Block b = e.getKey(); b.minX = v[0]; b.minY = v[1]; b.minZ = v[2]; b.maxX = v[3]; b.maxY = v[4]; b.maxZ = v[5]; }
    }
  }
  static FWorld newWorld() throws Exception {
    resetBlockBounds();
    CHUNKS.clear();
    ISaveHandler h = (ISaveHandler) Proxy.newProxyInstance(WSim.class.getClassLoader(), new Class<?>[]{ISaveHandler.class}, (p, m, a) -> null);
    FWorld w = new FWorld(h, WorldProvider.getProviderForDimension(0));
    W = w;
    w.rand = new ZeroRandom();
    for (Block b : new Block[]{Block.pistonBase, Block.pistonStickyBase}) setf(b, BlockPistonBase.class, "field_31048_b", false);
    return w;
  }
  // one client tick [Minecraft:1130-1142]
  static void clientTick() throws Exception {
    W.updateEntities();
    W.getWorldInfo().setWorldTime(W.getWorldInfo().getWorldTime() + 1L);   // [World:1639-1682] tick()
    W.TickUpdates(false);
  }

  // ---- parsing
  static String kv(String[] t, int from, String k, String d) { for (int i = from; i < t.length; i++) if (t[i].startsWith(k + "=")) return t[i].substring(k.length() + 1); return d; }
  static void silentSet(int x, int y, int z, int id, int meta) {
    Chunk c = W.getChunkFromBlockCoords(x, z);
    c.blocks[(x & 15) << 11 | (z & 15) << 7 | y] = (byte) id;
    c.data.setNibble(x & 15, y, z & 15, meta);
  }
  static final String[] KINDS = {"minecart", "chest_minecart", "furnace_minecart", "boat"};
  static void addEntity(String[] t) throws Exception {
    int type = -1; for (int i = 0; i < 4; i++) if (KINDS[i].equals(t[1])) type = i;
    if (type < 0) throw new RuntimeException("unsupported entity " + t[1]);
    double x = Double.parseDouble(t[2]), y = Double.parseDouble(t[3]), z = Double.parseDouble(t[4]);
    Entity e = type == 3 ? new EntityBoat(W, x, y, z) : new EntityMinecart(W, x, y, z, type);
    e.motionX = Double.parseDouble(t[5]); e.motionY = Double.parseDouble(t[6]); e.motionZ = Double.parseDouble(t[7]);
    if (e instanceof EntityMinecart) { EntityMinecart m = (EntityMinecart) e;
      m.fuel = Integer.parseInt(kv(t, 8, "fuel", "0")); m.pushX = Double.parseDouble(kv(t, 8, "pushx", "0")); m.pushZ = Double.parseDouble(kv(t, 8, "pushz", "0")); }
    setf(e, Entity.class, "rand", new Random(Long.parseLong(kv(t, 8, "seed", "0"))));
    W.entityJoinedWorld(e);
  }

  // ---- canonical dump (the C driver prints the same text)
  static int[] LO = new int[3], HI = new int[3];
  static String hexd(double d) { return Long.toHexString(Double.doubleToRawLongBits(d)); }
  static String hexf(float f) { return Integer.toHexString(Float.floatToRawIntBits(f)); }
  static String teStr(TileEntity te) throws Exception {
    TileEntityPiston m = (TileEntityPiston) te;
    return "piston " + nameOf(m.getStoredBlockID()) + " meta=" + m.getBlockMetadata() + " dir=" + m.func_31009_d() + " ext=" + (m.func_31015_b() ? 1 : 0)
      + " head=" + (m.func_31012_k() ? 1 : 0) + " prog=" + hexf((Float) getf(m, TileEntityPiston.class, "field_31022_k")) + " last=" + hexf((Float) getf(m, TileEntityPiston.class, "field_31020_l"))
      + (te.worldObj != null ? "" : " noworld") + (te.func_31006_g() ? " inv" : "");
  }
  @SuppressWarnings("unchecked")
  static String dump(int t) throws Exception {
    StringBuilder o = new StringBuilder("T " + t + "\n");
    for (int y = LO[1]; y <= HI[1]; y++) for (int z = LO[2]; z <= HI[2]; z++) for (int x = LO[0]; x <= HI[0]; x++) {
      Chunk c = W.getChunkFromBlockCoords(x, z);
      int id = (y >= 0 && y < 128) ? c.getBlockID(x & 15, y, z & 15) : 0, meta = (y >= 0 && y < 128) ? c.getBlockMetadata(x & 15, y, z & 15) : 0;
      Object te = ((Map<Object, TileEntity>) c.chunkTileEntityMap).get(new ChunkPosition(x & 15, y, z & 15));
      if (id == 0 && te == null && meta == 0) continue;
      o.append("B ").append(x).append(' ').append(y).append(' ').append(z).append(' ').append(nameOf(id)).append(' ').append(meta);
      if (te != null) o.append(" | ").append(teStr((TileEntity) te));
      o.append('\n');
    }
    for (Object e : W.loadedTileEntityList) { TileEntity te = (TileEntity) e; o.append("L ").append(te.xCoord).append(' ').append(te.yCoord).append(' ').append(te.zCoord).append(' ').append(teStr(te)).append('\n'); }
    for (Object e : (TreeSet<NextTickListEntry>) getf(W, World.class, "scheduledTickTreeSet")) { NextTickListEntry k = (NextTickListEntry) e;
      o.append("K ").append(k.xCoord).append(' ').append(k.yCoord).append(' ').append(k.zCoord).append(' ').append(nameOf(k.blockID)).append(' ').append(k.scheduledTime).append('\n'); }
    for (Object e : W.loadedEntityList) { Entity c = (Entity) e; int kind = c instanceof EntityBoat ? 3 : ((EntityMinecart) c).minecartType;
      o.append("E ").append(KINDS[kind]).append(' ').append(hexd(c.posX)).append(' ').append(hexd(c.posY)).append(' ').append(hexd(c.posZ)).append(' ')
       .append(hexd(c.motionX)).append(' ').append(hexd(c.motionY)).append(' ').append(hexd(c.motionZ)).append(' ').append(c.onGround ? 1 : 0).append(' ')
       .append(hexf((Float) getf(c, Entity.class, "fallDistance"))).append(" yaw=").append(hexf(c.rotationYaw)).append(' ')
       .append(kind == 3 ? 0 : ((Boolean) getf(c, EntityMinecart.class, "field_856_i")) ? 1 : 0);
      if (kind == 2) { EntityMinecart m = (EntityMinecart) c; o.append(" | fuel=").append(m.fuel).append(" push=").append(hexd(m.pushX)).append(',').append(hexd(m.pushZ)); }
      o.append('\n'); }
    return o.toString();
  }

  static String run(String startF, String trigF, int maxT) throws Exception {
    newWorld();
    List<String[]> start = new ArrayList<>(), trig = new ArrayList<>();
    for (String l : java.nio.file.Files.readAllLines(new File(startF).toPath())) { l = l.trim(); if (!l.isEmpty() && l.charAt(0) != '#') start.add(l.split("\\s+")); }
    for (String l : java.nio.file.Files.readAllLines(new File(trigF).toPath())) { l = l.trim(); if (!l.isEmpty() && l.charAt(0) != '#') trig.add(l.split("\\s+")); }
    long[] mn = {1L << 30, 1L << 30, 1L << 30}, mx = {-(1L << 30), -(1L << 30), -(1L << 30)};
    Set<Long> seen = new HashSet<>();
    for (String[] t : start) {
      if (t[0].equals("entity")) continue;
      int x = Integer.parseInt(t[0]), y = Integer.parseInt(t[1]), z = Integer.parseInt(t[2]);
      long[] c = {x, y, z}; for (int a = 0; a < 3; a++) { mn[a] = Math.min(mn[a], c[a]); mx[a] = Math.max(mx[a], c[a]); }
    }
    for (String[] t : trig) if (t.length >= 4 && !t[0].equals("noauto")) {
      long[] c = {Integer.parseInt(t[1]), Integer.parseInt(t[2]), Integer.parseInt(t[3])}; for (int a = 0; a < 3; a++) { mn[a] = Math.min(mn[a], c[a]); mx[a] = Math.max(mx[a], c[a]); }
    }
    for (int a = 0; a < 3; a++) { LO[a] = (int) mn[a] - 16; HI[a] = (int) mx[a] + 16; }
    LO[1] = Math.max(LO[1], 0); HI[1] = Math.min(HI[1], 127);
    for (String[] t : start) {
      if (t[0].equals("entity")) continue;
      int x = Integer.parseInt(t[0]), y = Integer.parseInt(t[1]), z = Integer.parseInt(t[2]);
      long key = ((long) x * 1000003L + z) * 256 + y; if (!seen.add(key)) continue;   // first line wins
      int id = idOf(t[3]); if (id == 36) throw new RuntimeException("piston_extension cannot be placed by a start file");
      silentSet(x, y, z, id, Integer.parseInt(kv(t, 4, "meta", "0")));
    }
    for (String[] t : start) if (t[0].equals("entity")) addEntity(t);
    List<int[]> pulses = new ArrayList<>();
    for (String[] t : trig) {
      if (t[0].equals("noauto")) continue;
      int x = Integer.parseInt(t[1]), y = Integer.parseInt(t[2]), z = Integer.parseInt(t[3]);
      switch (t[0]) {
        case "poke": W.setBlockAndMetadataWithNotify(x, y, z, idOf(t[4]), Integer.parseInt(kv(t, 5, "meta", "0"))); break;
        case "pulse": W.setBlockAndMetadataWithNotify(x, y, z, 69, 8 | Integer.parseInt(kv(t, 4, "meta", "5"))); pulses.add(new int[]{x, y, z}); break;
        case "use": { int id = W.getBlockId(x, y, z); if (id > 0) Block.blocksList[id].blockActivated(W, x, y, z, null); break; }
        case "update": { int id = W.getBlockId(x, y, z); if (id > 0) Block.blocksList[id].onNeighborBlockChange(W, x, y, z, 0); break; }
        default: throw new RuntimeException("bad trigger " + t[0]);
      }
    }
    StringBuilder out = new StringBuilder(dump(0));
    for (int t = 1; t <= maxT; t++) {
      clientTick();
      if (t == 1) for (int[] p : pulses) W.setBlockWithNotify(p[0], p[1], p[2], 0);
      out.append(dump(t));
    }
    return out.toString();
  }
  static String safeRun(String s, String t, int n) {
    try { return run(s, t, n); } catch (Throwable e) {
      StringWriter sw = new StringWriter(); e.printStackTrace(new PrintWriter(sw)); if (System.getenv("WSIM_TRACE") != null) System.err.println(sw);
      String[] ls = sw.toString().split("\n");
      return "JAVA-ERROR " + ls[0] + (ls.length > 1 ? " " + ls[1].trim() : "") + "\n";
    }
  }
  public static void main(String[] a) throws Exception {
    PrintStream real = System.out; System.setOut(System.err);   // game code prints diagnostics
    if (a[0].equals("--batch")) {
      for (String l : java.nio.file.Files.readAllLines(new File(a[1]).toPath())) {
        String[] t = l.trim().split("\\s+"); if (t.length < 4) continue;
        String r = safeRun(t[0], t[1], Integer.parseInt(t[2]));
        try (PrintWriter w = new PrintWriter(t[3])) { w.print(r); }
      }
    } else real.print(safeRun(a[0], a[1], Integer.parseInt(a[2])));
    real.flush();
  }
}
