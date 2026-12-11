import net.minecraft.world.level.block.Blocks;
import net.minecraft.world.level.block.state.BlockState;
public class Smoke { public static void main(String[] a) throws Exception {
  java.io.PrintStream o = System.out;
  net.minecraft.server.Bootstrap.bootStrap();
  BlockState s = Blocks.PISTON.defaultBlockState();
  o.println("state=" + s + " push=" + s.getPistonPushReaction() + " obsidian=" + Blocks.OBSIDIAN.defaultBlockState().getPistonPushReaction()+ " honey=" + Blocks.HONEY_BLOCK);
}}
