# ai/server_harness: the real Minecraft server code as a controllable simulator

One self-contained subfolder per game version: `MC1.12/` (Minecraft 1.12.2). 26.3 to come.
Each one runs the vanilla server jar headless and exposes a JSON-lines API on stdin / stdout (set the initial world, apply
triggers, tick, read the full world state every game tick), usable from any language. See `MC1.12/README.md`.
Game jars, mappings and build outputs are git-ignored (not redistributable).
