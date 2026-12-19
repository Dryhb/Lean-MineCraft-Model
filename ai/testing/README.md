# UM test bench

Compare the Lean engine (`lean/UM`) against real-game schematics (Litematica `.litematic`).

## Case = folder `cases/<name>/`
- `start.litematic`: world before the trigger. Block states only, no pending updates/ticks/events.
- `end.litematic` (OPTIONAL: without it the period finder decides, see below): world observed later in the game. Compared to the Lean world up to translation
  (both normalized to their min corner), air ignored. The game's tick count is NOT given to Lean.
- `scenario.json`: `{name, triggers:[] (optional manual pokes), max_ticks, origin:[x,y,z] (optional), notes}`.
  `origin` = world coords of the start litematic's min corner; run_case.py shifts start, end and triggers so the Lean world sits at
  those absolute coordinates (matters for the java.util.HashMap order of PistonBaseBlock.deleteAfterMove, ASSUMPTIONS L1). Default: none = coordinates as stored in the litematic.
- Generated: `start.txt end.txt trigger.txt trace.txt trace.json result.json`.

## Triggers (automatic)
No trigger input needed. For every observer in `start.litematic` the engine runs a separate simulation where that
observer "fires": `scheduleTick(pos, observer, 2)` before tick 1 (as if a block update hit its face at tick 0).
Optional manual triggers in `scenario.json` `triggers` (`{x,y,z,block}`, `redstone_block` or `observer facing=east`,
start-schematic coordinates) become `poke` lines (setBlock flags 3 before tick 1) and run as an extra run `manual`.
Triggers may also be `{x,y,z,kind}` with kind `fire` (that observer fires, as above) or `update` (one neighbour update delivered
to the block at x y z, e.g. a piston: checkIfExtend runs; no world change). `scenario.json` `auto_observers: false` skips the automatic
per-observer runs (`noauto` line). `trigger.txt` lines: `poke ...`, `fire x y z`, `update x y z`, `noauto`.
GUI `Trigger...`: list of start blocks (observers, pistons first) with a live 3D highlight, pick kind, set/add/clear, then runs the case.

## Run
Install once: `python3 -m venv testing/.venv && testing/.venv/bin/pip install pyside6 matplotlib litemapy`
(the stdlib NBT reader in `tools/` is what is actually used; litemapy is optional).
- `python3 testing/run_case.py <name>`: decode, `lake exe umtest` (cwd `lean/`), writes `result.json`, `trace.json`.
- Tabs (drag to reorder, Ctrl+Tab / Ctrl+Shift+Tab, middle click or Ctrl+W closes, `Tabs` menu goes to / reopens any tab): Tests, Statistics, Textures, Watcher, BF problems, BF manage, BF results, BF post analysis, BF extract.
  Statistics tab = all `stats.json` (written by run_case after every run, trusted source; CSV export of the same rows):
  motion (periodic / settles / oscillates / none), speed b/s and bar vs 80/13, period, disp/period, periodic-from tick, cycles,
  first match, match period (matching ticks repeat), sim tk/s (Lean `SIMTIME`, pure simulation) vs wall tk/s (incl. process start).
- GUI layout (menu bar; Alt + underlined letter opens a menu): Add tests (Add Ctrl+N, Add batch, Sandbox) | Modify tests (Edit = Add window prefilled: name, files, max ticks; replaces the old case,
  keeps triggers/notes; F2; Remove Del) | Run tests (Run selected F5, Run all Shift+F5, Trigger...) | Viewers (start/end/trace, `Textured 3D` toggle) | Tabs (Close tab, every tab) | Others
  (Export statistics = CSV of selected or all; Help > Tabs / Using the GUI). Table sorts by clicking a header (again = reverse; natural order for names).
  Runs: `lake build umtest` once, then up to 10 cases in parallel; inside a case the trigger runs are parallel Lean Tasks.
- trace.json ticks also carry `log`: the ghost log of that tick in execution order = every action: `["w",x,y,z,old,new,site]` write,
  `["s",x,y,z,type,trigger,prio,accepted]` scheduled tick, `["e",x,y,z,type,b0,b1,accepted]` block event,
  `["be",id,x,y,z,moved,dir,extending,source]` moving-block entity, `["phase",name]` markers (trigger / block ticks / block events /
  block entities; `serverTickPhased_run` proves the phased tick = `serverTick`). Undoing a tick's writes from tick t gives tick t-1
  exactly (checked on all 830 ticks of the cases), so action-by-action stepping is exact.
- 3D viewer: tick and action stepping (buttons, Left/Right, Shift+Left/Right), timeline, overlay (tick, action, phase, last action,
  trigger, selection), Follow machine (centre of the bbox of ticks t-2..t+2), left click = select (left panel: state + event timeline
  of that block, past greyed = future), right click = menu (set trigger fire/update/redstone block on face -> scenario + rerun,
  previous/next change, track as centre (follows moves via moving-block entities), compare to end target, copy).
- Sandbox (Add tests > Sandbox...): edit like Minecraft (left break, right place on face, wheel hotbar, middle orbit, Shift+middle pan,
  Ctrl+wheel zoom; facing as in the Java placement code; note blocks placed as harp/0), Run mode: right click sets triggers, Simulate,
  timeline keys start/end, Save as test (start/end litematic at the keys, origin = absolute coords, triggers, runs it -> stats).
- Textures tab: resource packs (zip/folder, drag and drop) + built-ins (piston arrows, purple moving block) -> `render3d/textures.py`
  rebuilds `render3d/vendor/assets.js` from `vendor/base.json` (vanilla 26.3 from mcmeta, Mojang assets: local use only).
- Textured 3D viewer `render3d/view3d.py` (deepslate WebGL in QtWebEngine, as vscode-nbt; assets via `render3d/fetch_assets.py`, Mojang assets local use only):
  slider/play for traces, click a block -> `blockClicked(x,y,z,state)` (Trigger dialog: click selects that block). Falls back to matplotlib `viewer.py`.
  Known: trigger outline not visible yet, moving_piston invisible.
- Slides for the project video (code, LaTeX, images, live 3D views): `start_slides.sh`, see `slides/README.md`.
- `testing/.venv/bin/python testing/gui.py`: case table (verdict colours, live refresh), Add test, Add test batch
  (pick `<n>s.litematic` + `<n>e.litematic` files; popup shows pairs/unpaired, name prefix, max ticks, run-after; cases `<prefix><n>`),
  Remove (confirm, deletes folder; Del), Rename (folder + scenario.json; F2), Run selected (F5)/all (QThread), Statistics,
  View start/end/trace (double-click = trace). Last directory is remembered (QSettings); status bar shows progress.
- Statistics (selected or all): wall time (`wall` in result.json), sim ticks/s = max_ticks * runs / wall, verdict, trigger,
  and speed from trace.json (`tools/speed.py`): start vs first matching tick, best translation by block-state voting
  (displacement, b/t, b/s = 20*b/t; `overlap` = matched/total blocks, low = block set did not just translate) and the period T
  if the trace repeats exactly up to translation (v, |v|_1/T, b/s, ratio to 80/13 b/s).
- `testing/.venv/bin/python testing/viewer.py <start.litematic|end.litematic|trace.json> [x y z]`: matplotlib 3D voxels,
  tick slider + play/step; optional x y z outlines the fired observer. Circle markers on faces: piston/sticky head side
  (white; black when extended = covered by head), observer output = back (blue; red when powered). Lit lamp bright yellow,
  unlit dark translucent; extended pistons dark, heads light (green = sticky), moving_piston translucent magenta, powered observer reddish.
- `archive/`: unused tools kept for reference (`make_synthetic.py`, one-off generator of the case `synthetic_push`).
- `BEHAVIORS.md`: checklist of game behaviours to record as new cases.

## Outputs
`result.json`: `verdict, match_ticks` (of the first matching run), `wall` (seconds), `trigger` (label of the first run that matched,
e.g. `observer 3 0 1`), `runs` (per run: `label, pos, match_ticks, best_tick, score` = diff size, `oos`), `message`.
`trace.json` (matching run, else closest): `{run, match_ticks, ticks:[{t, oos, blocks:[[x,y,z,"name[props]"]]}]}`,
tick 0 = start world; moving pistons included. Scan box follows the machine (bbox of previous tick + 16 margin).

## Verdicts
- `valid`: in some run, some tick t in 1..max_ticks has Lean world == end (all such ticks in `match_ticks`).
- `nomatch`: none; `message` has the diff at the closest tick (`-` Lean only, `+` target only) and `oos`.
- `error`: unsupported block (e.g. `moving_piston`), parse failure, or crash. Lean states containing
  `moving_piston` or an out-of-scope flag never count as a match.
Supported blocks: air sandstone glass cyan_glazed_terracotta redstone_block slime_block honey_block
observer note_block redstone_lamp piston sticky_piston piston_head. 

## Watcher tab (`watcher.py`, tests `test_watcher.py`, `test_watcher_gui.py <scratch dir>`)
- Polls a folder (default: Prism instance `minecraft/schematics`, read only) for new/modified files matching a regex (default `.*s\.litematic$`).
- Trigger search, 20 ticks per candidate, parallel, 1 s budget: each observer fires; else (no observers) update each piston;
  else (nothing moved) remove each redstone block. Rank: flying machine (by b/s) > moves (by block changes) > nothing.
  Chosen run rerun with 100 ticks if still changing at tick 19-20; viewer opens and plays. No candidate: right click a block in the viewer.
- Select rows (multi) > `Add to test bench`: case = file as start + `<name minus s>e.litematic` next to it as end (else asked), trigger and ticks found by the watcher. `Add files...` loads files already in the folder.
- Window shrinks to ~320x220: wide tabs (Textures, Watcher) scroll.

## Period finder (no end schematic needed)
A case without `end.litematic` is judged by `tools/speed.py`: the smallest non-zero period p such that, from some tick on, tick k+p equals
tick k translated by one constant vector (a start-up transient is allowed, >= 2 periods of evidence). `valid` = such a period exists
(period > 1 or displaced; "settles" is not valid), message = period, start tick, displacement, b/s. Otherwise `nomatch` with the closest
approximate repeats (`speed.near_periods`: period, displacement, differing blocks). With no trigger given, `run_case.find_trigger` asks the watcher
search for the trigger with the shortest period and stores it in `scenario.json`; the watcher ranks triggers the same way (periodic, shortest period first).
Add / Edit test / batch (`<n>s.litematic` alone) / watcher "Add to test bench" accept a missing end file.

## GUI notes
- Add / Edit test: `Add` and `Add + run` are separate buttons; optional "Details" text (credit, source, ...) is saved as `details.txt` in the case
  folder and shown in the `details` column of the Tests tab (tooltip = full text, also at the top of the detail pane).
- The bottom-left status is a console: one line shown, mouse wheel scrolls the history; a progress bar shows `done / total cases` during runs.

## BF results tab
`Tabs > BF results` (`bruteforce/resultstab.py`, was the "Pinhole DB" tab): read-only browser of a Problem's results database. Pick the problem
(`bruteforce/problem/<name>/problem.toml`; db = its `[results].db`, or "Other db..."); the search can keep running. Everything problem-specific comes from
the config: outcome codes, tower decoding (geometry + alphabet), fully built states (constant blocks + tower), trigger, tmax.
Top: per-run summary (progress, simulated, dead, max/mean gt, flying, loops, undecided, att/s, blocks, config vs db) and the gt histogram of the selected runs.
Bottom: query by run, outcome, gt range, "tower contains" (block codes, comma = all of), sort (longest gt first, height, index), max rows; presets
Longest dead / Flying machines / Loops. The table keeps the query's order until a header is clicked.
Double-click a row: the state is rebuilt, replayed with `umtest` (own process, nice 10, temp folder; `pulse x y z` trigger line = redstone block for 1 gt)
for gt+1 ticks (loop 100, flying t0+2 periods, undecided tmax) and shown in the 3D viewer. Right-click: add as test `<problem folder>_<run>_<index>`,
replay, copy tower names. Triggers: pulse / fire / update / poke (`problems.trigger_line`).

Right-click (several rows allowed): "Slideshow of the selected N in the 3D viewer" = one window with the embedded viewer; Left/Up and Right/Down step through the selection, Esc / Ctrl+W close.

## BF post analysis tab
`Tabs > BF post analysis` (`bruteforce/posttab.py`, logic in `bruteforce/postanalysis.py`, Qt-free, C runner `ai/flat/c/umpost`): pick a problem / run / filter exactly like in BF results,
"Analyse selection" collapses the results (only the count is shown) into irreducible classes: every trigger (update / observer fire / 1 gt redstone-block pulse) is tried; removing one block with the same period + displacement = useless block;
replacing a block by another with the same behaviour = same class (sandstone representative); same-cycle merge (machines that reach the same periodic cycle after a pre-period are one class). East-west mirror images are merged,
north-south only with the "merge N-S mirror" option (not exact for fire / pulse starts). Class list (representative, blocks, period, displacement, results, unique), detail panel and a dropdown of the original results;
double-click a class = 3D view of its representative. Right-click on selected classes: copy representative tower code(s), add as test(s), slideshow. Analyses are cached in `<db folder>/post/`. Headless: `postanalysis.py problem.toml RUN [--ns]`.
Details: bruteforce/BF_PROBLEMS_FEATURES.md.

## BF problems tab (define Problems and Runs)
`Tabs > BF problems` (`bruteforce/problemtab.py`, logic in `bruteforce/problems.py`): editor of `bruteforce/problem/<name>/problem.toml` (um-bf-problem/1).
- Left: problem (New / Copy = new folder, Delete = move to `problem/.trash/`, Folder), navigation Problem / Defaults / Alphabets / Prunes / Launcher / Runs,
  Add run (extends + depends on the last run) / Copy / Remove (refused while other runs extend or depend on it) / up / down, Save / Revert.
- Problem: name, title, description, results db, outcome codes. Alphabets: sets of code -> block state (the model's block set only, picker on
  double-click, red = not in the model). Prunes: name, status P/H, text. Launcher: generation script and the option form of BF manage.
- Defaults and Runs share one page: alphabet set, blocks (checked + order = digit order), `new` (must_extend; "auto" = blocks whose state is in no
  dependency), geometry (column start/dir or explicit cells, encoding varlen/fixed base k, lmax), origin, placement, constant blocks (table, picker,
  import a litematic or a test case's start.litematic with an origin offset), trigger (pulse / fire / update / poke), win (flying / dead >= min gt /
  custom hook), records, prunes + note, simulator engine. In a run every field is inherited (greyed, from Defaults or the `extends` run) or
  overridden (checkbox). Summary: inherited from, raw space, slots, run hash (identity of the results), whether the engine can run it.
- Bottom: live validation (errors / warnings / info; double-click jumps to the run). Preview: decode any index (Show state), View 3D (constant +
  state + trigger block), Simulate (one `umtest` run, trace in the 3D viewer), Launch run (engine check, then BF manage with --start-run).
- Engines (`problems.ENGINES`): `umbrute` implemented (pin-hole column only; its check lists what it cannot run), `lean-generic`, `gpu`, `external`
  planned (hooks: a `check` that reports "not implemented"). Save writes plain TOML (hand comments lost, previous file kept as `problem.toml.bak`;
  saving the pinhole file asks first); the written text must read back identically or nothing is saved.

Feature status (working / partial / placeholder), upgrades of 2026-12-03 (undo/redo, diff, import/export run, runs overview, results link,
estimates, codes -> index, layout view, add as test, launcher run fields): `bruteforce/BF_PROBLEMS_FEATURES.md`. Hover help on abbreviations
in all BF tabs comes from `bruteforce/ui.py` (GLOSSARY).

Unsaved edits are autosaved to `.problem.toml.autosave` (restore offered on open after a crash); `BF problems *` marks unsaved edits.

## Generic brute-force driver (any Problem, any simulator language)
`bruteforce/bfdriver.py --problem bruteforce/problem/<name>/problem.toml` runs the config's runs (enumeration, `new`, prunes in `bruteforce/prunes.py`,
batches, resume, same db / console as pinhole.py) with a worker program speaking `bruteforce/WORKER_PROTOCOL.md` (JSON lines on stdin/stdout).
Engines: `mock` (fake outcomes, pipeline tests), `lean-generic` (real Lean via one `umtest` per state, slow prototype), `external` / `gpu`
(`model.command` = the worker's argv). Win `dead` / `custom` (hooks in `bruteforce/hooks/`) and record `trace` are applied by the driver.
BF manage picks it with its "driver" selector (Launch run in BF problems chooses automatically from the run's engine).

## BF manage tab (start / watch / stop a brute-force search)
`Tabs > BF manage`. Reads the problem's `[launcher]` (in `bruteforce/problem/<name>/problem.toml`): generation script, its options (the form is built from
them: start run, workers, batch seconds, estimate seconds, tmax, y0, lmax-b, no-s1-prune, -y), progress / prompt regexes, default caps.
- Database panel (read-only): path, size of db + WAL/SHM, last change, free disk; per-run breakdown (raw total, done, %, simulated, pruned, flying,
  notable rows, CPU h, wall h, att/s/worker, stored bytes; refreshed every 5 s while running); `Status` (script `--status` in the console),
  `Backup copy...` (SQLite backup API: consistent while the search writes), `Other db...` (a new name = new db), `Open folder`.
- Launch: memory cap (systemd-run MemoryMax, no swap), CPU quota, nice; the full command is shown. Start warns if the script already runs
  elsewhere (e.g. a terminal: two writers on one db collide). Stop = Ctrl-C (the script saves the batches in flight and pauses; Start resumes);
  Kill = SIGKILL (last resort). Closing the GUI while a search runs asks, then stops it the same way.
- Console: script output; the `\r` progress line drives the progress bar + text (rate, ETA); a question (`Start run N? [y ...`) enables
  the y / n buttons, any other input goes through the stdin line. Searches started in a terminal are not shown (only the db panel sees them).

## BF extract tab (brute-force candidates -> shareable file)
`Tabs > BF extract`. Problem configs live in `bruteforce/problem/<name>/problem.toml` (format `um-bf-problem/1`: defaults, alphabets, prunes, `[[run]]`
with `extends`/`depends`; documented in the file). The tab loads a problem, opens its results db read-only (`[results].db`, or "Other db...") and checks each
run's config against the db's `runs.params` (column "config vs db"; mismatching runs are unticked). Tick runs, choose the outcomes kept in full
(flying by default; undecided, out of scope, dead >= 240) and N random others per run (uniform over simulated, non-flying indices; seeded), Preview, Export.
The export (`problem/<name>/extracts/*.json`, format `um-bf-extract/1`, one candidate per line) holds the resolved run configs, prune list with status,
and per candidate: run, index, tower, outcome, gt, info, replay length and the fully built state (constant blocks + tower, `"x,y,z block[props]"`
relative to the run origin). "Open extract..." reads such a file without the db: double-click replays (`umtest`), right-click adds as tests
(`<problem folder>_<run>_<index>`). Logic is Qt-free in `bruteforce/problems.py`.
