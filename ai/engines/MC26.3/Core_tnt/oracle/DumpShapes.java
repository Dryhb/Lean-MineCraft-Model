import net.minecraft.SharedConstants;
import net.minecraft.server.Bootstrap;
import net.minecraft.core.BlockPos;
import net.minecraft.core.Direction;
import net.minecraft.core.registries.BuiltInRegistries;
import net.minecraft.world.level.EmptyBlockGetter;
import net.minecraft.world.level.block.Block;
import net.minecraft.world.level.block.Blocks;
import net.minecraft.world.level.block.state.BlockState;
import net.minecraft.world.level.block.state.properties.Property;
import net.minecraft.world.phys.shapes.*;
import it.unimi.dsi.fastutil.doubles.DoubleList;
import java.io.PrintWriter;
import java.util.*;

/* Dumps getCollisionShape(EmptyBlockGetter, ZERO, CollisionContext.empty()) and getBlockSupportShape(EmptyBlockGetter, ZERO)
   of every state (waterlogged=false) of the Core_tnt block set (Core_entities + tnt, obsidian, dead_tube_coral_fan, oak_leaves), EXACTLY (shape class, sizes, per-axis coordinate list
   class + values as hex doubles, filled cells), as the C header c/engine/blockshapes.h (VS initialisers, see umvox.h).
   Usage: ./run.sh DumpShapes ../c/engine/blockshapes.h */
public class DumpShapes {
  static Block[] blocks() { return new Block[] {Blocks.AIR, Blocks.SANDSTONE, Blocks.GLASS, BuiltInRegistries.BLOCK.getValue(net.minecraft.resources.Identifier.withDefaultNamespace("cyan_glazed_terracotta")), Blocks.REDSTONE_BLOCK,
    Blocks.SLIME_BLOCK, Blocks.HONEY_BLOCK, Blocks.OBSERVER, Blocks.NOTE_BLOCK, Blocks.REDSTONE_LAMP, Blocks.PISTON, Blocks.STICKY_PISTON,
    Blocks.PISTON_HEAD, Blocks.IRON_TRAPDOOR, Blocks.SAND, Blocks.ANVIL, Blocks.OAK_SLAB, Blocks.OAK_FENCE_GATE, Blocks.COBBLESTONE_WALL,
    Blocks.RAIL, Blocks.POWERED_RAIL, Blocks.ACTIVATOR_RAIL, Blocks.DETECTOR_RAIL,
    Blocks.TNT, Blocks.OBSIDIAN, Blocks.DEAD_TUBE_CORAL_FAN, Blocks.OAK_LEAVES}; }
  static final Set<String> INSTR = Set.of("harp", "basedrum", "hat", "bass", "snare");

  /* the engine's bsStr format: block path [ props sorted by name, waterlogged omitted ] */
  @SuppressWarnings({"unchecked", "rawtypes"})
  static String key(BlockState s) {
    List<Property<?>> ps = new ArrayList<>(s.getProperties());
    ps.sort(Comparator.comparing(Property::getName));
    StringBuilder b = new StringBuilder(BuiltInRegistries.BLOCK.getKey(s.getBlock()).getPath());
    String sep = "[";
    for (Property p : ps) {
      if (p.getName().equals("waterlogged")) continue;
      b.append(sep).append(p.getName()).append('=').append(p.getName(s.getValue(p))); sep = ",";
    }
    if (!sep.equals("[")) b.append(']');
    return b.toString();
  }
  @SuppressWarnings({"unchecked", "rawtypes"})
  static boolean wanted(BlockState s) {
    for (Property p : s.getProperties()) {
      if (p.getName().equals("waterlogged") && (Boolean) s.getValue(p)) return false;
      if (s.is(Blocks.NOTE_BLOCK) && p.getName().equals("instrument") && !INSTR.contains(p.getName(s.getValue(p)))) return false;
    }
    return true;
  }
  static final Direction.Axis[] AX = {Direction.Axis.X, Direction.Axis.Y, Direction.Axis.Z};

  /* C initialiser of a VS: {kind, block, {n}, {cpr}, {{coords}}, {masks}} ; kind 0 empty, 1 cube, 2 array */
  static String vs(VoxelShape s) {
    if (s.isEmpty()) return "{0, 0, {0, 0, 0}, {0, 0, 0}, {{0}, {0}, {0}}, {0}}";
    int kind = s instanceof CubeVoxelShape ? 1 : 2;
    int[] n = new int[3]; String[] cpr = new String[3]; StringBuilder c = new StringBuilder("{");
    for (int a = 0; a < 3; a++) {
      DoubleList l = s.getCoords(AX[a]); n[a] = l.size() - 1;
      cpr[a] = l instanceof CubePointRange ? "1" : "0";
      c.append(a > 0 ? ", {" : "{");
      for (int i = 0; i < l.size(); i++) c.append(i > 0 ? ", " : "").append(Double.toHexString(l.getDouble(i)));
      c.append('}');
    }
    c.append('}');
    StringBuilder m = new StringBuilder("{");
    for (int x = 0; x < n[0]; x++) for (int y = 0; y < n[1]; y++) {
      long mask = 0;
      for (int z = 0; z < n[2]; z++) if (full(s, x, y, z)) mask |= 1L << z;
      m.append(x + y > 0 ? ", " : "").append("0x").append(Long.toHexString(mask));
    }
    m.append('}');
    return "{" + kind + ", " + (s == Shapes.block() ? 1 : 0) + ", {" + n[0] + ", " + n[1] + ", " + n[2] + "}, {" + cpr[0] + ", " + cpr[1] + ", "
      + cpr[2] + "}, " + c + ", " + m + "}";
  }
  /* cell (x, y, z) of the shape's DiscreteVoxelShape (protected field, read by reflection) */
  static java.lang.reflect.Field SHAPE;
  static boolean full(VoxelShape s, int x, int y, int z) {
    try {
      if (SHAPE == null) { SHAPE = VoxelShape.class.getDeclaredField("shape"); SHAPE.setAccessible(true); }
      return ((DiscreteVoxelShape) SHAPE.get(s)).isFull(x, y, z);
    } catch (ReflectiveOperationException e) { throw new RuntimeException(e); }
  }

  public static void main(String[] a) throws Exception {
    SharedConstants.tryDetectVersion(); Bootstrap.bootStrap();
    List<String> shapes = new ArrayList<>(); Map<String, Integer> ids = new HashMap<>();
    StringBuilder keys = new StringBuilder(); int nk = 0, ndiff = 0;
    for (Block blk : blocks()) for (BlockState s : blk.getStateDefinition().getPossibleStates()) {
      if (!wanted(s)) continue;
      String col = vs(s.getCollisionShape(EmptyBlockGetter.INSTANCE, BlockPos.ZERO, CollisionContext.empty()));
      String sup = vs(s.getBlockSupportShape(EmptyBlockGetter.INSTANCE, BlockPos.ZERO));
      int[] id = new int[2]; String[] v = {col, sup};
      for (int k = 0; k < 2; k++) {
        Integer i = ids.get(v[k]);
        if (i == null) { i = shapes.size(); shapes.add(v[k]); ids.put(v[k], i); }
        id[k] = i;
      }
      if (id[0] != id[1]) ndiff++;
      keys.append("  {\"").append(key(s)).append("\", ").append(id[0]).append(", ").append(id[1]).append("},\n"); nk++;
    }
    try (PrintWriter w = new PrintWriter(a.length > 0 ? a[0] : "blockshapes.h")) {
      w.println("/* GENERATED by oracle/DumpShapes.java from the real Minecraft 26.3 classes: do not edit.");
      w.println("   BSH_SHAPES: distinct VoxelShapes {kind 0 empty / 1 CubeVoxelShape / 2 ArrayVoxelShape, == Shapes.block(), sizes,");
      w.println("   coordinate list is a CubePointRange per axis, coordinates per axis, z-masks m[x * ny + y]}.");
      w.println("   BSH_KEYS: block state (bsStr format) -> collision shape (getCollisionShape(EmptyBlockGetter, ZERO,");
      w.println("   CollisionContext.empty())), support shape (getBlockSupportShape(EmptyBlockGetter, ZERO)). */");
      w.println("#define BSH_NSHAPES " + shapes.size());
      w.println("#define BSH_NKEYS " + nk);
      w.println("static const VS BSH_SHAPES[BSH_NSHAPES] = {");
      for (String s : shapes) w.println("  " + s + ",");
      w.println("};");
      w.println("static const struct { const char *k; uint16_t col, sup; } BSH_KEYS[BSH_NKEYS] = {");
      w.print(keys);
      w.println("};");
    }
    System.out.println("states " + nk + " shapes " + shapes.size() + " support!=collision " + ndiff);
  }
}
