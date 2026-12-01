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
- Tabs (drag to reorder, Ctrl+Tab / Ctrl+Shift+Tab, middle click closes, reopen from Others): Tests, Statistics.
  Statistics tab = all `stats.json` (written by run_case after every run, trusted source; CSV export of the same rows):
  motion (periodic / settles / oscillates / none), speed b/s and bar vs 80/13, period, disp/period, periodic-from tick, cycles,
  first match, match period (matching ticks repeat), sim tk/s (Lean `SIMTIME`, pure simulation) vs wall tk/s (incl. process start).
- GUI layout (left panel): Add tests (Add, Add batch) | Modify tests (Edit = Add window prefilled: name, files, max ticks; replaces the old case,
  keeps triggers/notes; F2) | Run tests (Run selected F5, Run all, Trigger...) | Viewers (start/end/trace, `Textured 3D` toggle) | Others
  (Statistics, Export statistics = CSV of selected or all). Table sorts by clicking a header (again = reverse; natural order for names).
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
- Window shrinks to ~260x210: left button bar scrolls vertically, wide tabs (Textures, Watcher) scroll.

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
