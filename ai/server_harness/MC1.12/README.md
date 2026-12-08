# Server harness: Minecraft 1.12.2

The **real vanilla 1.12.2 server code**, run headless as a world simulator that other programs control. The program sets the
initial world (blocks, tile-entity data, entities), applies triggers, advances game ticks, and reads the full world state after
every tick.

The folder is self-contained: everything needed is here except a Java runtime.

## Files
| path | what |
|---|---|
| `server_1_12.jar` | the vanilla 1.12.2 server jar (obfuscated). **Not redistributable: git-ignored** |
| `mappings/mcp.srg` | notch → MCP names, built from the public MCP 1.12.2 `joined.srg` + `mcp_stable-39` csv files (git-ignored) |
| `src/Remap.java` | own remapper (the JDK's internal ASM, hierarchy-aware) → `build/server_mcp.jar` |
| `src/WSim.java` | world construction, state parsing, tick phases, text trace (also the oracle of `ai/engines/MC1.12/Core_tnt`) |
| `src/Harness.java` | the JSON-lines API (below) |
| `src/DumpProps.java`, `src/DumpBoxes.java` | dumps of block facts / collision boxes and MathHelper tables (used to build the C engine) |
| `build.sh` | remaps the jar (once) and compiles `src/` → `build/` (git-ignored) |
| `harness.sh` | starts the API process; `harness.sh WSim start.txt trigger.txt ticks` = text mode |
| `clients/mc112.py`, `clients/example.c` | Python client, C example over pipes |
| `examples/tnt_duper.jsonl` | a protocol session: `./harness.sh < examples/tnt_duper.jsonl` |

## Requirements
- Build: a JDK ≥ 9 `javac`, needed because the remapper uses the JDK's internal ASM. Override the path with `JAVAC=...`.
- Run: a **Java 8** runtime, the 1.12.2 server's target. Override with `JAVA=...`.
- Defaults: the Prism launcher runtimes (`java-runtime-delta` and `jre-legacy`), else `javac` / `java` on the PATH.
- Startup takes about 1 s (game bootstrap). After that a new world costs a few ms.

## The simulated world
- **Server and world:**
  - A `WorldServer` subclass on an Unsafe-allocated `DedicatedServer` with no players.
  - Chunks are generated empty on demand. The harness loads all chunks within 64 blocks of everything placed.
  - y must stay in 0..255, as in the game.
- **Game rules:** doTileDrops = false, doEntityDrops = false (no item entities), randomTickSpeed = 0, doMobSpawning = false.
- **Randomness:**
  - `World.rand` returns 0 for every draw.
  - The PrimedTnt ignition angle (`Math.random`) is forced to 0. Pass `reset {"tnt_angle_zero": false}` to get vanilla randomness
    back.
- **One tick** runs the game-relevant `WorldServer.tick` phases in vanilla order:
  1. world time + 1;
  2. scheduled block ticks;
  3. block events;
  4. entities;
  5. tile entities.
- **Entities always tick:** the game would stop ticking them 300 ticks after the last player left; the harness doesn't.
- **Left out of a tick:** weather, spawning, villages, chunk unloading and saving.

## Protocol: one JSON object per line on stdin; one JSON response per line on stdout
On start the harness prints `{"ok":true,"ready":"minecraft 1.12.2"}`. Every response has `"ok"`; failures add `"error"`, and
the process keeps running. Game logs go to `build/harness.log`, never to stdout.

| request | effect |
|---|---|
| `{"cmd":"reset", "tnt_angle_zero":true, "margin":16}` | new empty world, time 0 (`margin`: default dump region = everything placed ± margin) |
| `{"cmd":"set","x":..,"y":..,"z":..,"block":"piston","props":{"facing":"up","extended":"false"}}` | **silent** placement: written into the chunk with no updates, no `onBlockAdded`, no observers. Note blocks: `"note":N,"powered":bool` |
| `{"cmd":"place","x":..,"y":..,"z":..,"block":"redstone_block","props":{},"flags":3}` | `World.setBlockState(pos, state, flags)`: the normal game placement with updates (a trigger). Answer `"changed"` |
| `{"cmd":"entity","type":T,"pos":[x,y,z],"motion":[vx,vy,vz],"props":{...}}` | spawns an entity (see below) |
| `{"cmd":"schedule","x":..,"y":..,"z":..,"block":"observer","delay":2}` | `scheduleUpdate` (e.g. fire an observer) |
| `{"cmd":"update","x":..,"y":..,"z":..,"from_block":"air"}` | `World.neighborChanged(pos, block, pos)` (a block update) |
| `{"cmd":"block_event","x":..,"y":..,"z":..,"id":0,"param":1}` | `addBlockEvent` for the block at pos |
| `{"cmd":"tick","n":N,"region":[x0,y0,z0,x1,y1,z1],"dump":true}` | runs N game ticks; `"states"` = the state after each tick (omit with `"dump":false`) |
| `{"cmd":"state","region":[...],"text":false}` | the current state (`"text":true` also gives the canonical text trace) |
| `{"cmd":"quit"}` | exits |

Notes on the requests:
- Blocks: 1.12 registry ids without `minecraft:` (`sticky_piston`, `golden_rail`, `cobblestone_wall`, `wooden_slab`, …).
  `props` are the 1.12 state properties; missing ones keep the default state.
- Entities, type `T`:
  - `falling_block`: `block=sand|anvil`, `time=N`. The block y is the given y; the game's +0.01 offset is applied.
  - `tnt`: `fuse=N`.
  - `minecart` / `chest_minecart` / `hopper_minecart` / `furnace_minecart`: `yaw`, `reverse`, `fuel`, `pushx`, `pushz`,
    `enabled`, and `slots=ITEM*N,,ITEM*N`.

**State** (after each tick or from `state`):
- `time`
- `blocks`: every non-air block, or tile-entity holder, in the region, as `{"pos":[x,y,z],"state":"<id> <prop>=<value>..."}`.
  Properties are sorted by name and the state is the stored one. A `te` field is added when a tile entity is present:
  - note block: `{type:"note", note, powered, invalid}`;
  - moving piston: `{type:"piston", state, facing, extending, source, progress, last_progress, has_world, invalid}`.
  The raw chunk map is read, because `World.getTileEntity` has side effects.
- `tickable_tile_entities`: in the game's tick order.
- `pending_ticks`: in execution order, as `{pos, block, time, priority}`.
- `entities`: in `loadedEntityList` order, as `{class, id, dead, pos, motion, pos_bits, motion_bits, on_ground, fall_distance,
  yaw, detail}`. The `*_bits` fields are the raw IEEE-754 bits in hex for exact comparison; `detail` is the text line also printed
  by the C engine.

## Examples
```sh
./build.sh                                   # once
./harness.sh < examples/tnt_duper.jsonl      # TNT duplication: tnt block at x=2 + a primed TNT after 4 ticks
python3 clients/mc112.py                     # sticky piston pushing slime, 4 ticks
cd clients && cc -o example example.c && ./example
```
Other languages (Rust, …) work the same way: spawn `harness.sh`, write request lines, read response lines.

## Text mode (comparison with the C engine)
`./harness.sh WSim start.txt trigger.txt ticks` prints the canonical trace used by `ai/engines/MC1.12/Core_tnt` (`umcases`
prints the same format). The input syntax is described in that model's README.
