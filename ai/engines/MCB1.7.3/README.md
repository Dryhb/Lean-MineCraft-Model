# MCB1.7.3

Minecraft **Beta 1.7.3** (folder `MCB1.7.3`, version string `"b1.7.3"`). No server jar existed in Beta: singleplayer ran the whole `World`
inside the client, so the engine is a transcription of the client's `World` / `Chunk` / block / entity code (MCP names).

Models: `Core_rails` (pistons, sticky pistons, rails, powered / detector rails, minecarts of all three kinds, fences, glass, soul sand,
sponge, trapdoors, stone slabs, wooden stairs, glowstone, one lever as the power source; boats on land; exact yaw). Exact against the real Beta 1.7.3 game code through
`Core_rails/oracle/WSim.java`. See `Core_rails/README.md`.

Note: the **activator rail does not exist in Beta 1.7.3** (it was added in 1.5): it is not in this model.
