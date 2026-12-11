// SHADOW of net.minecraft.server.level.ServerChunkCache (1.15.2) for the oracle: compiled to out/shadow and put BEFORE the jar on the
// classpath. The real class builds ChunkMap / light-engine threads / region files / a chunk generator; none of that is part of the
// simulated mechanics. Here: an "infinitely loaded" world of empty LevelChunks (created on demand, status FULL), every chunk is
// "entity ticking" and "ticking" (= the model's always-ticking assumption), no light engine work, no saving. The public API
// mirrors the methods ServerLevel / Level / LevelChunk / ServerTickList call on the real class [ServerChunkCache:101-500].
package net.minecraft.server.level;

import com.mojang.datafixers.DataFixer;
import java.io.File;
import java.util.*;
import java.util.concurrent.Executor;
import java.util.function.*;
import javax.annotation.Nullable;
import net.minecraft.core.BlockPos;
import net.minecraft.core.SectionPos;
import net.minecraft.network.protocol.Packet;
import net.minecraft.server.level.progress.ChunkProgressListener;
import net.minecraft.world.entity.Entity;
import net.minecraft.world.entity.ai.village.poi.PoiManager;
import net.minecraft.world.level.*;
import net.minecraft.world.level.biome.*;
import net.minecraft.world.level.chunk.*;
import net.minecraft.world.level.levelgen.structure.templatesystem.StructureManager;
import net.minecraft.world.level.lighting.LevelLightEngine;
import net.minecraft.world.level.storage.DimensionDataStorage;

public class ServerChunkCache extends ChunkSource {
   public final ChunkMap chunkMap = null;
   private final ServerLevel level;
   private final Map<Long, LevelChunk> chunks = new HashMap<>();
   private final LevelLightEngine light;
   private final DimensionDataStorage dataStorage;

   /** light engine whose work is a no-op (the model has no light) */
   static class NoLight extends LevelLightEngine {
      NoLight(LightChunkGetter g) { super(g, false, false); }
      @Override public void checkBlock(BlockPos p) {}
      @Override public void onBlockEmissionIncrease(BlockPos p, int i) {}
      @Override public boolean hasLightWork() { return false; }
      @Override public int runUpdates(int a, boolean b, boolean c) { return a; }
      @Override public void updateSectionStatus(SectionPos p, boolean b) {}
      @Override public void enableLightSources(ChunkPos p, boolean b) {}
   }

   public ServerChunkCache(ServerLevel var1, File var2, DataFixer var3, StructureManager var4, Executor var5, ChunkGenerator<?> var6,
                           int var7, ChunkProgressListener var8, Supplier<DimensionDataStorage> var9) {
      this.level = var1;
      this.light = new NoLight(this);
      File d = new File(System.getProperty("oracle.tmp", System.getProperty("java.io.tmpdir")), "oracle-data-" + ProcessHandle0.pid());
      d.mkdirs();
      this.dataStorage = new DimensionDataStorage(d, null);
   }
   static class ProcessHandle0 { static String pid() { return java.lang.management.ManagementFactory.getRuntimeMXBean().getName().split("@")[0]; } }

   private LevelChunk chunk(int x, int z) {
      long k = ChunkPos.asLong(x, z);
      LevelChunk c = chunks.get(k);
      if (c == null) {
         Biome[] b = new Biome[ChunkBiomeContainer.BIOMES_SIZE]; Arrays.fill(b, net.minecraft.world.level.biome.Biomes.PLAINS);
         c = new LevelChunk(level, new ChunkPos(x, z), new ChunkBiomeContainer(b));
         c.setFullStatus(() -> ChunkHolder.FullChunkStatus.ENTITY_TICKING);
         chunks.put(k, c);
      }
      return c;
   }
   @Nullable @Override public ChunkAccess getChunk(int x, int z, ChunkStatus s, boolean load) { return chunk(x, z); }
   @Override public String gatherStats() { return "oracle " + chunks.size(); }
   @Override public LevelLightEngine getLightEngine() { return light; }
   @Override public Level getLevel() { return level; }
   public int getTickingGenerated() { return chunks.size(); }
   public boolean pollTask() { return false; }
   public boolean isInAccessibleChunk(Entity e) { return true; }
   public void save(boolean b) {}
   public void tick(BooleanSupplier s) {}
   public int getPendingTasksCount() { return 0; }
   public ChunkGenerator<?> getGenerator() { return null; }
   public int getLoadedChunksCount() { return chunks.size(); }
   public void blockChanged(BlockPos p) {}
   public void onLightUpdate(LightLayer l, SectionPos p) {}
   public <T> void addRegionTicket(TicketType<T> t, ChunkPos p, int i, T v) {}
   public <T> void removeRegionTicket(TicketType<T> t, ChunkPos p, int i, T v) {}
   public void move(ServerPlayer p) {}
   public void removeEntity(Entity e) {}
   public void addEntity(Entity e) {}
   public void broadcastAndSend(Entity e, Packet<?> p) {}
   public void broadcast(Entity e, Packet<?> p) {}
   public void setViewDistance(int i) {}
   public DimensionDataStorage getDataStorage() { return dataStorage; }
   public PoiManager getPoiManager() { return null; }
   public Collection<LevelChunk> allChunks() { return chunks.values(); }
}
