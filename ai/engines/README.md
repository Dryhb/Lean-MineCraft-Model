# ai/engines: simulation engines per Minecraft version

Layout:

    ai/engines/<version>/<model>/      e.g. MC26.3/Core_slimestone/
        model.json                     machine-readable description (schema: schema.md)
        README.md                      human notes: build, run, validation, limits
        c/                             C sources of the engine + drivers

- `<version>`: `MC` + game version (`MC26.3`, `MC1.12`, `MC1.8`; betas `MCB1.7.3` with version string `"b1.7.3"`). A version folder without model folders
  (only a README.md) is shown as "planned" on the catalogue page.
- `<model>`: one set of simulated game features (e.g. pistons/slime only vs. with rails/minecarts). Different
  feature sets of the same version are different models; a model built from another sets `derived_from`.

## Add a version
`mkdir ai/engines/MCx.y` + a short README.md ("planned, no model yet").

## Add a model
1. `mkdir ai/engines/MCx.y/<Model>/c` and put the sources there.
2. Write `model.json` (all fields of schema.md are required; be honest: `"partial"` / limits / validation as measured).
3. Write `README.md` (build + run commands, what was validated, limits).
4. Regenerate the page (below).

## Regenerate the catalogue page
    python3 ai/tools/make_engines_page.py      # writes docs/engines.html (linked from docs/index.html)
The script fails with a clear message if a model.json misses a required field or has a bad status.

## Models (MC26.3), each derived from the previous one
| model | adds | checked against |
|---|---|---|
| Core_slimestone | pistons, slime/honey, observers, note blocks, lamp, trapdoor (= locked ai/flat engine) | Lean model (byte-identical) |
| Core_extended | sand, anvil, oak slab, fence gate, cobblestone wall, 4 rails; block shapes | hand-derived scenario tests [H] |
| Core_entities | exact VoxelShapes, entities: falling blocks, pistons vs entities, 4 minecarts | Java oracle (real 26.3 code), 0 mismatches |
| Core_tnt | TNT + primed TNT (random kick = 0 [H], explosion = 253), obsidian, oak leaves, dead coral fan | Java oracle + scenario tests |

Every model must keep the old-block behaviour of its parent byte-identical (46 cases in ai/testing/cases).
Lessons for porting these models to other game versions: `LESSONS.md`.

## Java oracle (Core_entities, Core_tnt)
`<model>/oracle/run.sh <Class>` compiles and runs a harness against the real 26.3 jar headless (Java 25 + javac from the
Prism runtime): DumpShapes (exact collision shapes -> c/engine/blockshapes.h), DumpMth (Mth trig tables ->
mthtables.h), CollideCheck (tests/vox_check.sh), EntSim (fake ServerLevel running real entity code, tests/ent_check.sh).

## Java references
Each model's C engine links its lines to the decompiled Java (hand-written `<model>/java_refs_map.json`, checked):
through the Lean model's refs, or directly (`"_java"` section: C code the Lean model does not cover); C-only helpers
need a documented [H] behaviour (`"_c_only"`). The tool fails on any unmapped C function.
`python3 ai/engines/tools/javarefs.py ai/engines/<version>/<model> [--annotate]` (writes `<model>/java_refs.json`,
shown as a coverage line on docs/engines.html). Regenerate the page after it.

## Reference table (Java / Lean / C per model)
`python3 ai/tools/make_engines_page.py` also writes `docs/engines_refs.html` and `ai/engines/REFERENCES.csv`: one row per
Java reference of the Lean model (class:lines of the 26.3 source, what, Lean file:line), one column per model (its C lines,
`none: why`, or UNMAPPED), plus the C-only helpers with their [H] behaviour. Columns come from each model's `java_refs.json`.

## Starting a new model
`python3 ai/engines/tools/new_model.py MC1.12 Core_slimestone --from MC26.3/Core_slimestone` copies the parent's C and
`java_refs_map.json`, sets `derived_from`, status "in progress" and an empty validation, and runs javarefs.py: the new
column appears in the table at once. Then adapt the C and re-run `javarefs.py --annotate`: every anchor the change broke
fails loudly (fix it in the map, or mark it `{"none": why}` when the game version has no such code). For another game
version the Java lines differ: give that version's lines in the anchor's `"show"`.
