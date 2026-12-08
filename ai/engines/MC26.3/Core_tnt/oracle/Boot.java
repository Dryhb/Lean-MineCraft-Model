import net.minecraft.SharedConstants;
import net.minecraft.server.Bootstrap;
import net.minecraft.world.level.block.Blocks;
import net.minecraft.world.level.EmptyBlockGetter;
import net.minecraft.core.BlockPos;
import net.minecraft.world.phys.shapes.CollisionContext;
public class Boot {
  public static void main(String[] a) {
    SharedConstants.tryDetectVersion(); Bootstrap.bootStrap();
    var s = Blocks.OAK_SLAB.defaultBlockState().getCollisionShape(EmptyBlockGetter.INSTANCE, BlockPos.ZERO, CollisionContext.empty());
    System.out.println("slab: " + s + " " + s.getClass().getSimpleName() + " ys=" + s.getCoords(net.minecraft.core.Direction.Axis.Y));
  }
}
