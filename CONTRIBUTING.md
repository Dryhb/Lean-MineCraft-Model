# Contributing

Thanks for helping! The project proves facts about Minecraft flying machines on a Lean model of the game
(see `README.md`). Three ways to contribute: **proofs**, **game recordings** (checking the model against the game),
and **machine searches**.

## Ground rules for proofs
- Lean 4.36, no Mathlib. Build with a memory cap (Lean can freeze a machine):
  `systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0 lake build UM.Speed.X` (in `ai/lean`).
- No `sorry`, no new axioms: every result file ends with `#print axioms <thm>`, which must list only
  `propext`, `Classical.choice`, `Quot.sound`. No `native_decide`; concrete facts use `decide +kernel`.
- Unproved engine facts are allowed only as **named hypotheses** (`def X : Prop`, passed as an argument), never as
  axioms, and must be listed as `[H]` in `docs/BEST_BOUNDS.md`.
- Tag claims in docs and PR descriptions: **[P]** proved in Lean, **[P']** proved but the English is a far rewording,
  **[H]** not proved.
- Keep `docs/BEST_BOUNDS.md` up to date when you add a bound. Start from `ai/lean/CLAUDE.md` (results map, working
  proof templates, open problems) and the open-problem issues.

## Model changes
The model files `ai/lean/UM/{Basic,Block,State,Resolver,HashOrder,Engine,Tick,Flying}.lean` are frozen: editing them
invalidates every proof. A change (bug fix, new block such as more immovable blocks, a new game version) needs an
issue first with the game-code references (file and line of the decompiled 26.3 source), then a new
`MODEL_VERSION`, and all proofs must rebuild.

## Game recordings (checking the model)
A test case is a folder `ai/testing/cases/<name>/` with `start.litematic` (world before the trigger),
`end.litematic` (world observed later in the game) and `scenario.json` (see `ai/testing/README.md`).
Send them in a pull request; the maintainer runs them locally with the test bench
(`ai/testing/start_gui.sh`, or `python3 ai/testing/run_case.py <name>`). Litematic and JSON files are data only;
pull requests must not touch scripts when they only add cases.

## Machine searches and the leaderboard
`umsearch` (2 pistons + 1 source + slime) and `umsearch3` (3 pistons + 1 redstone block) enumerate small worlds and
report machines that repeat shifted. Run them on spare CPUs (`nice`, leave a core free) and submit hits with the world
and the search command. Verified machines go to `docs/LEADERBOARD.md`.

## Legal
No Minecraft code or Mojang assets in the repository (see `NOTICE.md`, `.gitignore`). Code is MIT, docs CC BY 4.0.
