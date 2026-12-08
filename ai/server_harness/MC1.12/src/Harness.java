// Harness: the REAL vanilla 1.12.2 server code as a controllable world simulator, driven by a JSON-lines protocol on
// stdin / stdout (one request object per line, one response object per line). Any language can drive it by starting
//   ./harness.sh            (see README.md for the protocol)
// and writing requests to its stdin. Built on WSim (world construction, state parsing, tick phases).
//
// World: WorldServer subclass with an Unsafe-allocated DedicatedServer (no players), chunks generated empty on demand,
// doTileDrops / doEntityDrops false, randomTickSpeed 0, doMobSpawning false, World.rand returns 0 for every draw.
// Tick = the game-relevant WorldServer.tick phases in vanilla order: totalTime + 1, scheduled ticks, block events,
// entities (always ticking), tile entities. The PrimedTnt ignition angle (Math.random) is forced to 0 by default.
import java.io.*; import java.util.*;
import com.google.gson.*;
import net.minecraft.block.*; import net.minecraft.block.state.IBlockState; import net.minecraft.entity.Entity;
import net.minecraft.init.*; import net.minecraft.tileentity.*; import net.minecraft.util.math.*; import net.minecraft.world.*;
import net.minecraft.world.chunk.Chunk;

public class Harness {
  static int[] lo = null, hi = null;   // bounds of everything placed (default dump region = bounds +- MARGIN)
  static int MARGIN = 16;

  static void grow(int x, int y, int z) {
    if (lo == null) { lo = new int[]{x, y, z}; hi = new int[]{x, y, z}; }
    int[] p = {x, y, z}; for (int i = 0; i < 3; i++) { lo[i] = Math.min(lo[i], p[i]); hi[i] = Math.max(hi[i], p[i]); }
    for (int cx = (x >> 4) - 4; cx <= (x >> 4) + 4; cx++) for (int cz = (z >> 4) - 4; cz <= (z >> 4) + 4; cz++)   // entities need chunks within 32 blocks
      WSim.W.getChunkProvider().provideChunk(cx, cz);
  }
  static int ii(JsonObject o, String k, int d) { return o.has(k) ? o.get(k).getAsInt() : d; }
  static String ss(JsonObject o, String k, String d) { return o.has(k) ? o.get(k).getAsString() : d; }
  static BlockPos pos(JsonObject o) { return new BlockPos(o.get("x").getAsInt(), o.get("y").getAsInt(), o.get("z").getAsInt()); }
  /** block id + props object -> state; extra keys (note block TE: note, powered) returned in ex */
  static IBlockState state(JsonObject o, Map<String, String> ex) {
    List<String> t = new ArrayList<>(); t.add(ss(o, "block", "air"));
    if (o.has("props")) for (Map.Entry<String, JsonElement> e : o.getAsJsonObject("props").entrySet()) t.add(e.getKey() + "=" + e.getValue().getAsString());
    return WSim.parseState(t.toArray(new String[0]), 0, ex);
  }

  // ---- state output
  static JsonArray region(JsonObject req) {
    JsonArray r = new JsonArray();
    if (req != null && req.has("region")) return req.getAsJsonArray("region");
    int[] a = lo == null ? new int[]{0, 0, 0} : lo, b = hi == null ? new int[]{0, 0, 0} : hi;
    for (int v : new int[]{a[0] - MARGIN, Math.max(0, a[1] - MARGIN), a[2] - MARGIN, b[0] + MARGIN, Math.min(255, b[1] + MARGIN), b[2] + MARGIN}) r.add(v);
    return r;
  }
  static JsonObject te(TileEntity te) throws Exception {
    JsonObject o = new JsonObject();
    o.addProperty("invalid", te.isInvalid());
    if (te instanceof TileEntityNote) { TileEntityNote n = (TileEntityNote) te; o.addProperty("type", "note"); o.addProperty("note", n.note); o.addProperty("powered", n.previousRedstoneState); return o; }
    if (te instanceof TileEntityPiston) { TileEntityPiston m = (TileEntityPiston) te; o.addProperty("type", "piston");
      o.addProperty("state", WSim.stateStr(m.getPistonState())); o.addProperty("facing", m.getFacing().getName());
      o.addProperty("extending", m.isExtending()); o.addProperty("source", m.shouldPistonHeadBeRendered());
      o.addProperty("progress", WSim.fget(m, "progress")); o.addProperty("last_progress", WSim.fget(m, "lastProgress")); o.addProperty("has_world", te.hasWorld()); return o; }
    o.addProperty("type", te.getClass().getSimpleName()); return o;
  }
  static JsonArray dbl(double... v) { JsonArray a = new JsonArray(); for (double d : v) a.add(d); return a; }
  static JsonArray bits(double... v) { JsonArray a = new JsonArray(); for (double d : v) a.add(WSim.hexd(d)); return a; }
  static JsonObject entity(Entity e) throws Exception {
    JsonObject o = new JsonObject();
    o.addProperty("class", e.getClass().getSimpleName()); o.addProperty("id", e.getEntityId()); o.addProperty("dead", e.isDead);
    o.add("pos", dbl(e.posX, e.posY, e.posZ)); o.add("motion", dbl(e.motionX, e.motionY, e.motionZ));
    o.add("pos_bits", bits(e.posX, e.posY, e.posZ)); o.add("motion_bits", bits(e.motionX, e.motionY, e.motionZ));
    o.addProperty("on_ground", e.onGround); o.addProperty("fall_distance", e.fallDistance); o.addProperty("yaw", e.rotationYaw);
    o.addProperty("detail", WSim.entStr(e));   // same text as the C engine's trace line
    return o;
  }
  @SuppressWarnings("unchecked")
  static JsonObject state(JsonObject req) throws Exception {
    JsonArray r = region(req); int[] q = new int[6]; for (int i = 0; i < 6; i++) q[i] = r.get(i).getAsInt();
    JsonObject o = new JsonObject(); o.addProperty("time", WSim.W.getTotalWorldTime());
    JsonArray blocks = new JsonArray();
    for (int y = q[1]; y <= q[4]; y++) for (int z = q[2]; z <= q[5]; z++) for (int x = q[0]; x <= q[3]; x++) {
      BlockPos p = new BlockPos(x, y, z); IBlockState st = WSim.W.getBlockState(p);
      TileEntity t = WSim.W.getChunk(p).getTileEntityMap().get(p);       // raw map: World.getTileEntity has side effects
      if (st.getBlock() == Blocks.AIR && t == null) continue;
      JsonObject b = new JsonObject(); b.add("pos", ints(x, y, z)); b.addProperty("state", WSim.stateStr(st));
      if (t != null) b.add("te", te(t));
      blocks.add(b);
    }
    o.add("blocks", blocks);
    JsonArray tick = new JsonArray();
    for (TileEntity t : WSim.W.tickableTileEntities) { JsonObject b = te(t); b.add("pos", ints(t.getPos().getX(), t.getPos().getY(), t.getPos().getZ())); tick.add(b); }
    o.add("tickable_tile_entities", tick);
    JsonArray pend = new JsonArray();
    for (NextTickListEntry k : (Set<NextTickListEntry>) WSim.getf(WSim.W, WorldServer.class, "pendingTickListEntriesTreeSet")) {
      JsonObject b = new JsonObject(); b.add("pos", ints(k.position.getX(), k.position.getY(), k.position.getZ()));
      b.addProperty("block", Block.REGISTRY.getNameForObject(k.getBlock()).getPath()); b.addProperty("time", k.scheduledTime); b.addProperty("priority", k.priority);
      pend.add(b);
    }
    o.add("pending_ticks", pend);
    JsonArray ents = new JsonArray(); for (Object e : WSim.W.loadedEntityList) ents.add(entity((Entity) e));
    o.add("entities", ents);
    if (req != null && req.has("text") && req.get("text").getAsBoolean()) { WSim.LO = new int[]{q[0], q[1], q[2]}; WSim.HI = new int[]{q[3], q[4], q[5]}; o.addProperty("text", WSim.dump((int) WSim.W.getTotalWorldTime())); }
    return o;
  }
  static JsonArray ints(int... v) { JsonArray a = new JsonArray(); for (int d : v) a.add(d); return a; }

  // ---- commands
  static JsonObject handle(JsonObject req) throws Exception {
    String cmd = req.get("cmd").getAsString(); JsonObject res = new JsonObject();
    switch (cmd) {
      case "reset": WSim.W = WSim.newWorld(); lo = hi = null; WSim.FORCE_TNT = req.has("tnt_angle_zero") ? req.get("tnt_angle_zero").getAsBoolean() : true;
        if (req.has("margin")) MARGIN = req.get("margin").getAsInt(); break;
      case "set": { BlockPos p = pos(req); grow(p.getX(), p.getY(), p.getZ()); Map<String, String> ex = new HashMap<>();
        if (req.has("note")) ex.put("note", req.get("note").getAsString()); if (req.has("powered")) ex.put("powered", req.get("powered").getAsBoolean() ? "1" : "0");
        IBlockState st = state(req, ex); WSim.silentSet(p, st, ex); break; }
      case "place": { BlockPos p = pos(req); grow(p.getX(), p.getY(), p.getZ());
        res.addProperty("changed", WSim.W.setBlockState(p, state(req, new HashMap<>()), ii(req, "flags", 3))); break; }
      case "entity": { JsonArray ps = req.getAsJsonArray("pos"), mv = req.has("motion") ? req.getAsJsonArray("motion") : dbl(0, 0, 0);
        grow((int) Math.floor(ps.get(0).getAsDouble()), (int) Math.floor(ps.get(1).getAsDouble()), (int) Math.floor(ps.get(2).getAsDouble()));
        List<String> t = new ArrayList<>(Arrays.asList("entity", req.get("type").getAsString()));
        for (int i = 0; i < 3; i++) t.add(ps.get(i).getAsString()); for (int i = 0; i < 3; i++) t.add(mv.get(i).getAsString());
        if (req.has("props")) for (Map.Entry<String, JsonElement> e : req.getAsJsonObject("props").entrySet()) t.add(e.getKey() + "=" + e.getValue().getAsString());
        boolean f = WSim.FORCE_TNT; WSim.FORCE_TNT = false; WSim.addEntity(t.toArray(new String[0])); WSim.FORCE_TNT = f;
        res.addProperty("entities", WSim.W.loadedEntityList.size()); break; }
      case "schedule": { BlockPos p = pos(req); WSim.W.scheduleUpdate(p, Block.getBlockFromName(ss(req, "block", "observer")), ii(req, "delay", 2)); break; }
      case "update": { BlockPos p = pos(req); WSim.W.neighborChanged(p, Block.getBlockFromName(ss(req, "from_block", "air")), p); break; }
      case "block_event": { BlockPos p = pos(req); WSim.W.addBlockEvent(p, WSim.W.getBlockState(p).getBlock(), ii(req, "id", 0), ii(req, "param", 0)); break; }
      case "tick": { int n = ii(req, "n", 1); boolean dump = !req.has("dump") || req.get("dump").getAsBoolean(); JsonArray st = new JsonArray();
        for (int i = 0; i < n; i++) { WSim.serverTick(); if (dump) st.add(state(req)); }
        res.add("states", st); res.addProperty("time", WSim.W.getTotalWorldTime()); break; }
      case "state": res.add("state", state(req)); break;
      case "quit": res.addProperty("ok", true); OUT.println(res); OUT.flush(); System.exit(0);
      default: throw new IllegalArgumentException("unknown cmd " + cmd);
    }
    res.addProperty("ok", true);
    return res;
  }

  static PrintStream OUT;
  public static void main(String[] a) throws Exception {
    OUT = new PrintStream(new FileOutputStream(FileDescriptor.out), false, "UTF-8");
    Bootstrap.register();
    System.setOut(System.err);                       // game / log output never mixes with the protocol
    WSim.W = WSim.newWorld(); WSim.FORCE_TNT = true;
    BufferedReader in = new BufferedReader(new InputStreamReader(System.in, "UTF-8"));
    JsonParser jp = new JsonParser(); Gson g = new GsonBuilder().disableHtmlEscaping().create();
    OUT.println("{\"ok\":true,\"ready\":\"minecraft 1.12.2\"}"); OUT.flush();
    for (String l; (l = in.readLine()) != null; ) {
      l = l.trim(); if (l.isEmpty() || l.startsWith("#")) continue;
      JsonObject res;
      try { res = handle(jp.parse(l).getAsJsonObject()); }
      catch (Throwable e) { res = new JsonObject(); res.addProperty("ok", false); res.addProperty("error", String.valueOf(e)); }
      OUT.println(g.toJson(res)); OUT.flush();
    }
  }
}
