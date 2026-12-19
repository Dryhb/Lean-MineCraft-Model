# MCB1.7.3 / Core_rails oracle (real Beta 1.7.3 code, headless)

## Build / run
- `./run.sh <Class> [args]` compiles with the Prism JDK 21 `javac` (`-source 8 -target 8 -sourcepath .`) against
  `ai/Other_MC_version/mcp_map_b173/client_mcp.jar` (the Beta 1.7.3 client jar remapped to MCP names) and runs on the Prism `jre-legacy` (Java 8) under
  `systemd-run ... MemoryMax=6G MemorySwapMax=0`, niced. Use absolute file paths (run.sh does `cd`). `WSIM_TRACE=1` prints Java stack traces of failed runs.
- `./run.sh WSim start.txt trigger.txt maxTicks` -> trace on stdout (game diagnostics go to stderr); `WSim --batch list.txt` (`start trigger ticks outfile` per line).
- Tests: `../tests/wsim_check.py`, `../tests/run_scenarios.py` (`ORACLE_ONLY=1`: Java side alone). Files go to `out/` (git-ignored).

## How it works
`WSim.FWorld` extends the real `World` (stub `ISaveHandler`, in-memory chunk provider `EmptyGen` creating empty 128-high chunks on demand, `EntityItem`
spawns dropped, lighting calls no-ops). One tick = `Minecraft.runTick`: `updateEntities()`, world time + 1, `TickUpdates(false)`. Start blocks are written
straight into the chunk arrays (no updates); entities are built with `new EntityMinecart(world, x, y, z, type)` / `new EntityBoat(world, x, y, z)`, motion set, `Entity.rand = new Random(seed)`.
Block bounds that blocks mutate are reset before each run. A Java exception becomes the single line `JAVA-ERROR ...`; the checker requires the C engine
to report `ABORT 253` for those runs.
