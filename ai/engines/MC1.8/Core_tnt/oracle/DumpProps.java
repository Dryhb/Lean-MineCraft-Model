// DumpProps: facts of every block state of the model's 1.8.9 block set, read from the real jar (bootstrap + the empty oracle world):
// state | meta pushReaction nc= pw= te= hard= note= full= top= (same columns as 1.12) + 1.8-only: opq= (isOpaqueCube) solid= (Material.isSolid) blocksMov=.
// 1.8.9 specifics: pushReaction = Block.getMobilityFlag() = Material mobility (0 NORMAL, 1 DESTROY, 2 BLOCK) [BlockPistonBase.canPush reads it];
// nc = Block.isNormalCube(); te = Block.hasTileEntity() (instanceof ITileEntityProvider); top = World.doesBlockHaveSolidTopSurface at the
// state placed in the oracle world; hard = Block.getBlockHardness(world,pos) at that placement. note = instrument of a note block ON TOP of
// this block (1.8.9 TileEntityNote.triggerNote: material rock 1, sand 2, glass 3, wood 4, else 0; no clay / gold / wool / ice / bone).
// Usage: run.sh DumpProps > out/props.txt
import net.minecraft.block.*; import net.minecraft.block.state.IBlockState; import net.minecraft.block.material.Material;
import net.minecraft.init.*; import net.minecraft.util.BlockPos; import net.minecraft.world.World;
public class DumpProps {
  // observer and cyan_glazed_terracotta of the 1.12 set do not exist in 1.8.9
  static final String[] SET = {"air","sandstone","glass","redstone_block","slime","noteblock",
    "redstone_lamp","lit_redstone_lamp","piston","sticky_piston","piston_head","piston_extension","iron_trapdoor","sand","anvil",
    "wooden_slab","double_wooden_slab","fence_gate","cobblestone_wall","rail","golden_rail","activator_rail","detector_rail","tnt",
    "obsidian","leaves"};
  // instrument ids as 1.8.9 TileEntityNote.triggerNote: 0 harp, 1 bd (rock), 2 snare (sand), 3 hat (glass), 4 bass (wood)
  static int noteId(IBlockState s) { Material m = s.getBlock().getMaterial(); int i = 0;
    if (m == Material.rock) i = 1; if (m == Material.sand) i = 2; if (m == Material.glass) i = 3; if (m == Material.wood) i = 4; return i; }
  static String mob(int f) { return f == 0 ? "NORMAL" : f == 1 ? "DESTROY" : f == 2 ? "BLOCK" : "?" + f; }
  public static void main(String[] a) throws Exception {
    java.io.PrintStream o = System.out; Bootstrap.register(); System.setOut(o);
    WSim.W = WSim.newWorld();
    for (int cx = -1; cx <= 1; cx++) for (int cz = -1; cz <= 1; cz++) WSim.W.getChunkProvider().provideChunk(cx, cz);
    BlockPos pos = new BlockPos(0, 100, 0);
    for (String n : SET) { Block b = Block.getBlockFromName(n); o.println("DEFAULT " + WSim.stateStr(b.getDefaultState()));
      for (IBlockState s : b.getBlockState().getValidStates()) {
        String ss = WSim.stateStr(s);
        if (n.equals("sandstone") && b.getMetaFromState(s) != 0) continue;
        if ((n.equals("wooden_slab") || n.equals("double_wooden_slab") || n.equals("leaves")) && !ss.contains("variant=oak")) continue;
        if (n.equals("cobblestone_wall") && !ss.contains("variant=cobblestone")) continue;
        if (n.equals("sand") && !ss.contains("variant=sand")) continue;
        WSim.silentSet(pos, s, new java.util.HashMap<String, String>());
        String hard; try { hard = "" + b.getBlockHardness(WSim.W, pos); } catch (Throwable t) { hard = "ERR"; }
        o.println(ss + " | " + b.getMetaFromState(s) + " " + mob(b.getMobilityFlag()) + " nc=" + (b.isNormalCube() ? 1 : 0) + " pw=" + (b.canProvidePower() ? 1 : 0)
          + " te=" + (b.hasTileEntity() ? 1 : 0) + " hard=" + hard + " note=" + noteId(s) + " full=" + (b.isFullCube() ? 1 : 0)
          + " top=" + (World.doesBlockHaveSolidTopSurface(WSim.W, pos) ? 1 : 0) + " opq=" + (b.isOpaqueCube() ? 1 : 0)
          + " solid=" + (b.getMaterial().isSolid() ? 1 : 0) + " blocksMov=" + (b.getMaterial().blocksMovement() ? 1 : 0));
        WSim.silentSet(pos, Blocks.air.getDefaultState(), new java.util.HashMap<String, String>());
        WSim.W.removeTileEntity(pos);
      } }
  }
}
