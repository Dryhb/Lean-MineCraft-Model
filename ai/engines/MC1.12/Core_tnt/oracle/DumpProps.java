// DumpProps: facts of every block state of the model's 1.12 block set, read from the real jar (bootstrap only, no world):
// state | meta | pushReaction | isNormalCube | canProvidePower | hasTileEntity | hardness | material note id | isFullCube | isTopSolid
import net.minecraft.block.*; import net.minecraft.block.state.IBlockState; import net.minecraft.block.material.Material;
import net.minecraft.init.*;
public class DumpProps {
  static final String[] SET = {"air","sandstone","glass","cyan_glazed_terracotta","redstone_block","slime","observer","noteblock",
    "redstone_lamp","lit_redstone_lamp","piston","sticky_piston","piston_head","piston_extension","iron_trapdoor","sand","anvil",
    "wooden_slab","double_wooden_slab","fence_gate","cobblestone_wall","rail","golden_rail","activator_rail","detector_rail","tnt",
    "obsidian","leaves"};
  static int noteId(IBlockState s) { Material m = s.getMaterial(); int i = 0;
    if (m == Material.ROCK) i = 1; if (m == Material.SAND) i = 2; if (m == Material.GLASS) i = 3; if (m == Material.WOOD) i = 4;
    Block b = s.getBlock(); if (b == Blocks.CLAY) i = 5; if (b == Blocks.GOLD_BLOCK) i = 6; if (b == Blocks.WOOL) i = 7;
    if (b == Blocks.PACKED_ICE) i = 8; if (b == Blocks.BONE_BLOCK) i = 9; return i; }
  public static void main(String[] a) {
    java.io.PrintStream o = System.out; Bootstrap.register(); System.setOut(o);
    for (String n : SET) { Block b = Block.getBlockFromName(n); o.println("DEFAULT " + WSim.stateStr(b.getDefaultState()));
      for (IBlockState s : b.getBlockState().getValidStates()) {
        if (n.equals("sandstone") && s.getBlock().getMetaFromState(s) != 0) continue;
        if ((n.equals("wooden_slab") || n.equals("double_wooden_slab") || n.equals("leaves")) && !s.toString().contains("variant=oak")) continue;
        if (n.equals("cobblestone_wall") && !s.toString().contains("variant=cobblestone")) continue;
        if (n.equals("sand") && !s.toString().contains("variant=sand")) continue;
        o.println(WSim.stateStr(s) + " | " + b.getMetaFromState(s) + " " + s.getPushReaction() + " nc=" + (s.isNormalCube() ? 1 : 0) + " pw=" + (s.canProvidePower() ? 1 : 0)
          + " te=" + (b.hasTileEntity() ? 1 : 0) + " hard=" + s.getBlockHardness(null, null) + " note=" + noteId(s) + " full=" + (s.isFullCube() ? 1 : 0) + " top=" + (s.isTopSolid() ? 1 : 0));
      } }
  }
}
