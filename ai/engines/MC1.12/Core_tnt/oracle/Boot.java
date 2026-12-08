import net.minecraft.init.Bootstrap; import net.minecraft.init.Blocks; import net.minecraft.block.state.IBlockState;
public class Boot { public static void main(String[] a) {
  java.io.PrintStream o=System.out; long t=System.nanoTime(); Bootstrap.register(); System.setOut(o);
  IBlockState s = Blocks.PISTON.getDefaultState();
  System.out.println(s + " push=" + s.getPushReaction() + " normalCube=" + s.isNormalCube() + " " + (System.nanoTime()-t)/1e9 + "s");
  System.out.println(Blocks.TNT.getDefaultState()+" "+Blocks.OBSIDIAN.getDefaultState().getPushReaction()+" "+Blocks.LEAVES.getDefaultState().getPushReaction()+" "+Blocks.ANVIL.getDefaultState().getPushReaction());
}}
