import net.minecraft.server.Bootstrap; import net.minecraft.world.level.block.Blocks; import net.minecraft.world.level.block.state.BlockState;
public class Boot { public static void main(String[] a) {
  java.io.PrintStream o = System.out; long t = System.nanoTime(); Bootstrap.bootStrap(); System.setOut(o);
  BlockState s = Blocks.PISTON.defaultBlockState();
  System.out.println(s + " push=" + s.getPistonPushReaction() + " " + (System.nanoTime() - t) / 1e9 + "s");
}}
