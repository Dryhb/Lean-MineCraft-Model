Repo: /home/dryhb/Documents/MC/AI/Ultimate_Model. Read CLAUDE.md first (rules: no commits, never pkill, memory caps
for heavy runs: `systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 ...`, tag claims [P]/[P']/[H],
short reports). Then read, in order: ai/engines/LESSONS.md (lessons from the 26.3 models: follow its workflow and
the porting checklist, section 12), ai/engines/README.md, ai/engines/schema.md, and the 26.3 model you port:
ai/engines/MC26.3/Core_tnt/ (README.md, SPEC.md, model.json, c/, tests/, oracle/) plus its entity specs
ai/engines/MC26.3/Core_entities/SPEC_entities.md and SPEC_minecarts.md.

GOAL: build ai/engines/MC1.12/Core_tnt = the same feature set as MC26.3/Core_tnt, but EXACT for Minecraft 1.12.2:
pistons / sticky pistons, slime, observers, note block, redstone lamp, redstone block, iron trapdoor, sand, anvil,
slab, fence gate, cobblestone wall, rails (normal, powered, activator, detector), obsidian, leaves, dead coral fan
ONLY IF it exists in 1.12 (coral does not exist before 1.13: drop it and say so), TNT; entities: falling blocks,
pistons pushing entities, minecarts (normal, chest, hopper, furnace; inventories count), primed TNT.
Blocks that do not exist in 1.12 (honey, glazed terracotta exists, check each) are dropped and listed.
Same scope rules as 26.3 Core_tnt: no random generator emulation (random values = 0, each site [H]), TNT
explosion = stop with 253 (out of scope), anvil damage roll / random hopper source choice = 253, drops ignored.

SOURCE: decompiled 1.12.2 source at /src_1_12/ (if that path does not exist, look for src_1_12 under the user's home
and the repo and ask before decompiling anything yourself). Cite it as [Class:lines] with REAL line numbers of
those files, and record what you used in ai/notes/SOURCES.txt (never add Mojang source to the repo: keep it outside
or in a git-ignored folder, check .gitignore). Mappings differ from 26.3 (MCP/yarn names): keep a short name map
in your SPEC.md.

THE C ENGINE MUST BE REWRITTEN TO 1.12 CODE, not trusted from 26.3. Re-read in the 1.12 source, at least:
world tick phase order (WorldServer.tick: block ticks, block events, entities, tile entities), the neighbour
update order and the absence of 26.3's CollectingNeighborUpdater (1.12 updates are recursive, depth-first),
setBlockState flags, observer/shape-update equivalents (1.12 has no updateShape: observers use
observedNeighborChanged), scheduled tick ordering (NextTickListEntry), block event queue, piston code
(BlockPistonBase.doMove / BlockPistonStructureHelper, push limit 12, TileEntityPiston incl. entity pushing and
0-tick behaviour), quasi-connectivity, rails (BlockRailBase, BlockRailPowered, BlockRailDetector, rail state logic),
entity tick order (loadedEntityList order, not entity sections), Entity.move / collision (AxisAlignedBB lists from
addCollisionBoxToList, NOT 26.3 VoxelShapes: port 1.12's collision exactly), falling blocks, primed TNT, minecarts
(EntityMinecart* classes), push reactions (EnumPushReaction), conductor rules (isNormalCube), random draw sites.
Every difference from 26.3 goes into a table "26.3 vs 1.12" in SPEC.md with refs on both sides.

STARTING POINT: `python3 ai/engines/tools/new_model.py MC1.12 Core_tnt --from MC26.3/Core_tnt` gives the folder,
the reference map (Lean refs are 26.3 code: for each anchor give the 1.12 lines in "show" or mark {"none": why})
and a model.json to rewrite. The Lean model is 26.3 only: no Lean re-check exists for 1.12.

VALIDATION (the 1.12 oracle is the key tool, LESSONS section 3): run the REAL 1.12.2 jar headless (Java 8 runtime:
find one from the user's launchers, e.g. the Prism/MultiMC Ornithe-1.12.2 instance; ask if none). Build: exact
collision boxes of every block state (dumped into a C header), entity trajectories on a fake/minimal world with the
real 1.12 entity code (falling blocks, minecarts, primed TNT with random forced to 0), thousands of random
scenarios compared bit-exactly (doubles as hex), 0 mismatches. Where the oracle cannot run (block reactions), use
hand-derived scenario tests citing the 1.12 code, plus a mutation check (break 2-3 lines, tests must fail).
Port tests/tests.json scenarios with RE-DERIVED expectations (do not copy 26.3 results).
Also run the classic 1.12 behaviours as tests: quasi-connectivity, a 0-tick, a slime flying machine, a TNT duper
(1.12 dupers use slime + rails/carpets, not coral: find which mechanism duplicates TNT in 1.12 from the code).

FINISH: README.md (blocks, entity line syntax, OOS list, [H] list, 26.3-vs-1.12 differences), model.json (status
"in progress"), `python3 ai/engines/tools/javarefs.py ai/engines/MC1.12/Core_tnt --annotate` with 0 unmapped /
0 errors (direct 1.12 refs in "_java"; the tool resolves Java ranges against ai/src: add an option or a per-model
source root so 1.12 refs resolve against /src_1_12, and keep 26.3 models working), then
`python3 ai/tools/make_engines_page.py`. Add what you learned to ai/engines/LESSONS.md (new section "1.12").
Keep a RESUME.md in the model folder whenever you stop before the end. Report (<= 200 words): implemented,
oracle results, tests, speed, [H]/OOS points, the main 26.3 vs 1.12 differences.
