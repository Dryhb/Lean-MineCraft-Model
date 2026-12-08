import net.minecraft.SharedConstants;
import net.minecraft.server.Bootstrap;
import net.minecraft.core.BlockPos;
import net.minecraft.core.Direction;
import net.minecraft.world.level.EmptyBlockGetter;
import net.minecraft.world.level.block.Block;
import net.minecraft.world.level.block.Blocks;
import net.minecraft.world.level.block.piston.MovingPistonBlock;
import net.minecraft.world.level.block.piston.PistonMovingBlockEntity;
import net.minecraft.world.level.block.state.BlockState;
import net.minecraft.world.phys.AABB;
import net.minecraft.world.phys.shapes.*;
import it.unimi.dsi.fastutil.doubles.DoubleList;
import java.io.*;
import java.lang.reflect.Field;
import java.util.*;

/* Java side of the umvox.h oracle test: answers the query file of tests/vox_test.c (`vox_test gen`) with the real 26.3
   classes (moving-piston shapes via a real PistonMovingBlockEntity + its getCollisionShape). Output format = vox_test run.
   Usage: ./run.sh CollideCheck q.txt > java.txt */
public class CollideCheck {
  static Map<String, BlockState> STATES = new HashMap<>();
  static Map<Integer, VoxelShape> UN = new HashMap<>();
  static Field SHAPE;
  static final Direction.Axis[] AX = {Direction.Axis.X, Direction.Axis.Y, Direction.Axis.Z};

  static VoxelShape ref(String r) {
    if (r.equals("-")) return Shapes.empty();
    if (r.startsWith("U:")) return UN.get(Integer.parseInt(r.substring(2)));
    return st(r.substring(2)).getCollisionShape(EmptyBlockGetter.INSTANCE, BlockPos.ZERO, CollisionContext.empty());
  }
  static BlockState st(String k) { BlockState s = STATES.get(k); if (s == null) throw new RuntimeException("no state " + k); return s; }
  static String bits(double d) { return String.format("%016x", Double.doubleToRawLongBits(d)); }
  static String dump(VoxelShape s) throws Exception {
    if (s.isEmpty()) return "E";
    DiscreteVoxelShape d = (DiscreteVoxelShape) SHAPE.get(s);
    StringBuilder b = new StringBuilder();
    b.append(s instanceof CubeVoxelShape ? 'C' : 'A').append(s == Shapes.block() ? 1 : 0)
     .append(' ').append(d.getXSize()).append(' ').append(d.getYSize()).append(' ').append(d.getZSize());
    for (int a = 0; a < 3; a++) {
      DoubleList l = s.getCoords(AX[a]);
      b.append(' ').append(l instanceof CubePointRange ? 'c' : 'l');
      for (int i = 0; i < l.size(); i++) b.append(i > 0 ? "," : ":").append(bits(l.getDouble(i)));
    }
    b.append(" m");
    for (int x = 0; x < d.getXSize(); x++) for (int y = 0; y < d.getYSize(); y++) {
      long m = 0; for (int z = 0; z < d.getZSize(); z++) if (d.isFull(x, y, z)) m |= 1L << z;
      b.append(' ').append(Long.toHexString(m));
    }
    return b.toString();
  }
  static double p(String t) { return Double.parseDouble(t); }
  static AABB box(String[] t, int i) { return new AABB(p(t[i]), p(t[i + 1]), p(t[i + 2]), p(t[i + 3]), p(t[i + 4]), p(t[i + 5])); }

  public static void main(String[] a) throws Exception {
    SharedConstants.tryDetectVersion(); Bootstrap.bootStrap();
    for (Block blk : DumpShapes.blocks()) for (BlockState s : blk.getStateDefinition().getPossibleStates())
      if (DumpShapes.wanted(s)) STATES.put(DumpShapes.key(s), s);
    SHAPE = VoxelShape.class.getDeclaredField("shape"); SHAPE.setAccessible(true);
    Field progress = PistonMovingBlockEntity.class.getDeclaredField("progress"); progress.setAccessible(true);
    Field progressO = PistonMovingBlockEntity.class.getDeclaredField("progressO"); progressO.setAccessible(true);
    Field noclipF = PistonMovingBlockEntity.class.getDeclaredField("NOCLIP"); noclipF.setAccessible(true);
    @SuppressWarnings("unchecked") ThreadLocal<Direction> NOCLIP = (ThreadLocal<Direction>) noclipF.get(null);
    PrintWriter out = new PrintWriter(new BufferedWriter(new OutputStreamWriter(System.out), 1 << 16));
    BufferedReader in = new BufferedReader(new FileReader(a[0]));
    for (String line; (line = in.readLine()) != null; ) {
      String[] t = line.trim().split(" +");
      switch (t[0]) {
      case "P" -> {
        int id = Integer.parseInt(t[1]); Direction dir = Direction.from3DDataValue(Integer.parseInt(t[3]));
        boolean ext = t[4].equals("1"), src = t[5].equals("1"); float pr = Integer.parseInt(t[6]) * 0.5F; int nc = Integer.parseInt(t[7]);
        BlockState mp = Blocks.MOVING_PISTON.defaultBlockState().setValue(MovingPistonBlock.FACING, dir);
        PistonMovingBlockEntity be = new PistonMovingBlockEntity(BlockPos.ZERO, mp, st(t[2]), dir, ext, src);
        progress.setFloat(be, pr); progressO.setFloat(be, pr);
        NOCLIP.set(nc < 0 ? null : Direction.from3DDataValue(nc));
        VoxelShape s = be.getCollisionShape(EmptyBlockGetter.INSTANCE, BlockPos.ZERO);
        NOCLIP.set(null);
        UN.put(id, s); out.println("P " + id + " " + dump(s));
      }
      case "U" -> {
        int id = Integer.parseInt(t[1]); VoxelShape x = ref(t[2]), y = ref(t[3]).move(p(t[4]), p(t[5]), p(t[6]));
        VoxelShape u = Shapes.or(x, y);
        UN.put(id, u); out.println("U " + id + " " + dump(u) + " | " + dump(Shapes.joinUnoptimized(x, y, BooleanOp.OR)));
      }
      case "Q" -> {
        VoxelShape s = ref(t[1]);
        if (!t[2].equals("N")) s = s.move(p(t[2]), p(t[3]), p(t[4]));
        out.println("Q " + bits(s.collide(AX[Integer.parseInt(t[5])], box(t, 6), p(t[12]))));
      }
      case "L" -> {
        int k = Integer.parseInt(t[1]); List<VoxelShape> l = new ArrayList<>();
        for (int j = 0; j < k; j++) l.add(ref(t[2 + 4 * j]).move(p(t[3 + 4 * j]), p(t[4 + 4 * j]), p(t[5 + 4 * j])));
        int q = 2 + 4 * k;
        out.println("L " + bits(Shapes.collide(AX[Integer.parseInt(t[q])], box(t, q + 1), l, p(t[q + 7]))));
      }
      case "J" -> {
        VoxelShape s = ref(t[1]).move(p(t[2]), p(t[3]), p(t[4]));
        out.println("J " + (Shapes.joinIsNotEmpty(s, Shapes.create(box(t, 5)), BooleanOp.AND) ? 1 : 0));
      }
      default -> { }
      }
    }
    out.flush();
  }
}
