# MC26.3 / Core_slimestone

C engine for Minecraft Java 26.3 piston / slime / honey / observer machines: a line-by-line transcription of the Lean
model (`ai/lean/UM/{Basic,Block,State,Resolver,HashOrder,Engine,Tick}.lean`). **Untrusted** speed engine: results
count only where the Lean model (umbrute / umtest) re-checked them. Facts: `model.json`. Full history and limits:
`ai/flat/README.md` (the original location; the locked reference build `ai/flat/c/umflat.c` stays there).

## Layout (`c/`)
- `engine/umengine.h`: the engine (copied 2026-12-06 from `ai/flat/c/engine/umengine.h` = locked `umflat.c` lines 20-908, then annotated; this copy may now diverge: it is the one to tweak).
- `engine/umrun.h`: run layer (reset, repeat snapshots, `um_classify`, optional per-tick win hook `um_win`).
- `drv_pinhole.c` -> `umpinhole`, `drv_cases.c` -> `umcases`, `drv_shapes.c` -> `umshapes`; `build.sh` builds them.

## Outcome codes
0..240 dead after n gt, 249 left the world (shapes), 250 flying (repeats shifted), 251 loop in place, 252 undecided,
253 out of the model's scope (fuel / oos), 254 C box or capacity overflow (re-run on Lean).

## Validation (empirical [H], see model.json)
umpinhole == umflat on 50.4M indices; umcases == umflat_big on 45 cases; 44 cases == Lean umtest per tick;
production pin-hole runs identical to the Lean umbrute database; shapes runs 0 Lean mismatches.

## Java references (`@ref` / `@java` lines)
Chain: Java `ai/src/**/Class.java` lines (not in the repo) <- every `[Class:lines]` of the Lean model (`ai/lean/UM/*.lean`,
key `Engine.lean:182 Class:a-b`) -> C lines, through the hand-written `java_refs_map.json` (anchors = C code snippets, so
comment lines never shift them; each must match exactly one place). `python3 ai/engines/tools/javarefs.py ai/engines/MC26.3/Core_slimestone --annotate`
checks the map (every Lean ref mapped, every anchor unique, every Java range inside its file), rewrites the comment lines and
writes `java_refs.json`; it writes nothing if anything fails. Comments only: `gcc -fpreprocessed -E` output is unchanged.
- `/* @ref Lean: Engine.lean:224 neighborChanged | Java: [NeighborUpdater:61-93] */` above a function;
- `/* @java [RedstoneLampBlock:28-42] lamp (Lean Engine.lean:222, 4 lines) */` above a statement range.
2026-12-06: 127 Lean refs, 126 linked, 1 without C counterpart (isPushable height/border checks, world = Z^3).
After editing the C: re-run the tool; a moved/renamed snippet fails loudly, fix the anchor in the map.
C code with no Lean ref (iron trapdoor branch of neighborChanged, C-only helpers) has no Java link yet.
