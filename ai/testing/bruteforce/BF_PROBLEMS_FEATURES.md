# BF problems tab: feature status (2026-12-03, second pass: autosave, housekeeping, generic driver)

Tab `BF problems` of the test bench GUI (`ai/testing/gui.py` > Tabs). Code: `bruteforce/problemtab.py` (Qt editor),
`bruteforce/problems.py` (config semantics, validation, TOML writer, engine registry), `bruteforce/ui.py` (hover glossary).
Config files: `bruteforce/problem/<name>/problem.toml` (format `um-bf-problem/1`).

Legend:
- **Working**: does what it says end to end, checked in a headless GUI test.
- **Partial**: works, with a stated limitation.
- **Prototype**: runs end to end through the generic driver, but with a slow or fake simulator (the real fast simulator is open:
  language not chosen; it plugs in through `WORKER_PROTOCOL.md`).
- **Placeholder**: UI and config field exist and are validated, but nothing executes them yet (a hook for later work).
- **Info only**: stored or shown, no effect on any computation.

## Problem-level editing
| Feature | Status | Notes |
|---|---|---|
| Open problem (combo of `problem/*/problem.toml`) | Working | asks before discarding unsaved edits; reopens the last problem at start (QSettings) |
| **Autosave / crash recovery** | Working | unsaved edits -> `.problem.toml.autosave` next to the file (1.5 s after the last edit, atomic write); opening a problem with a differing autosave offers Restore / Delete / Cancel (keep it); removed on save, revert, discard. Status shows "autosaved hh:mm:ss" |
| Unsaved marker in the tab title (`BF problems *`), close guard (Save / Discard / Cancel when the GUI closes) | Working | |
| Rescan (problem list), Restore deleted... (from `problem/.trash/`), Load .bak (version before the last save, as unsaved edits) | Working | |
| Buttons enabled only when they apply (Save / Revert / Changes when dirty, Undo / Redo at the ends, run buttons with a run selected) | Working | |
| Splitter sizes remembered | Working | QSettings `UltimateModel/testbench` |
| New problem (template with defaults, alphabet set A = od, ou) | Working | new folder `problem/<name>/`; engine defaults to `lean-generic` (prototype, slow; switch to mock to test the pipeline) |
| Copy problem | Working | results db reset to `results.sqlite3` so two problems never share results |
| Delete problem | Working | moves the folder to `problem/.trash/<name>_<time>`; result dbs outside the folder untouched |
| Problem page: name, title, description, results db path, outcome codes | Working | codes are used by BF results / extract / manage |
| Alphabets page: sets, codes, block states, picker, red = not in the model | Working | block set = the model's (`tools/decode.py`, MODEL_VERSION); property values checked |
| Prunes page: name, status P/H, text | Info only | rules implemented by name: umbrute (Lean) and `prunes.py` (generic driver, Python ports, 0 mismatches vs the Lean results on 47,678 sampled indices of runs 2, 4, 5, 6) |
| Launcher page: script, db flag, status args, progress / prompt regexes, option table | Working | drives the BF manage form |
| Launcher option "run field" (`from`, e.g. `--tmax` <- `win.tmax`) | Working | BF manage fills the option when a run is chosen or launched; validated against every run |
| Save (plain TOML, `.bak`, round-trip check, Ctrl+S) | Working | hand-written comments are lost (asks first; old file kept as `.bak`) |
| Revert, Undo / Redo (200 snapshots, Ctrl+Z / Ctrl+Shift+Z) | Working | text fields keep their own Ctrl+Z while focused; use the buttons there |
| Changes... (unified diff of unsaved edits) | Working | |
| Keyboard: Ctrl+S, Ctrl+Z / Ctrl+Shift+Z, F5 (reload results db), Ctrl+F (run filter); in the tree: Delete, Ctrl+D (copy run), Alt+Up / Alt+Down | Working | |
| Run filter (text box above the tree) | Working | matches the run label (id, alphabet, extends, progress) |

## Runs
| Feature | Status | Notes |
|---|---|---|
| Add / copy / remove / reorder runs | Working | remove refused while another run extends or depends on it |
| Inheritance: Defaults <- `extends` chain <- run, per field (override checkbox) | Working | geometry, trigger, win, model are inherited / overridden as a whole table |
| Defaults page: per-field "in defaults" checkbox | Working | unchecked = not defined in `[defaults]` (each run must set it) |
| Change run id (references in extends / depends follow) | Working | |
| `depends` + `new` (must_extend), "auto" new | Working | auto = codes whose block state is in no dependency's alphabet (sets may differ) |
| Alphabet: set + checked codes in digit order (up / down) | Working | |
| Geometry `column` (start + i*dir, lmax) | Working | the only geometry umbrute can search |
| Geometry `cells` (explicit slot list) | Prototype | searchable with the generic driver (mock / lean-generic / external); prunes need a vertical column |
| Encoding `varlen-base-k` | Working | |
| Encoding `fixed-base-k` | Prototype | same as cells |
| Origin, placement `silent` | Working | other placement modes: none defined |
| Constant blocks: table, picker, import litematic / test case (origin offset) | Working | blocks outside the model are imported and shown in red |
| Trigger `pulse` (redstone block, 1 gt) | Working | umbrute, umtest, test cases |
| Trigger `fire`, `update`, `poke` | Prototype | generic driver + lean-generic (umtest trigger line); umbrute supports only the pulse |
| Pulse longer than 1 gt | Placeholder | editable, rejected by validation (umtest `pulse` = 1 gt) |
| Win `flying` (+ tmax) | Working | umbrute |
| Win `dead` (min gt) | Working (generic driver) | dead after >= min gt -> row code `win` (254) in table special |
| Win `custom` (hook `hooks.<module>:<function>(record) -> bool`) | Working (generic driver) | called in the driver on every simulated state, whatever the worker's language; examples in `hooks/example.py`; hook import checked by validation |
| Records gt, period, t0, velocity, zt, runtime | Working (umbrute); Prototype (lean-generic: zt always 0) | |
| Record `trace` | Working (generic driver) | traces of winning states in table `traces` (zlib JSON), at most `win.trace_limit` (default 100) per run; BF results > right-click > Open stored trace |
| Prunes per run + note | Partial | names checked against the Prunes table and the engine's list; the rules themselves live in the engine |
| Engine `umbrute` + version field | Working | check lists exactly why a run cannot be run (geometry, constant, trigger, alphabet prefix of series A/B, win, prunes, records) |
| Engine `mock` | Working (fake results) | `bfworker_mock.py`: deterministic fake outcomes; tests formats, calls, db, tabs. NEVER real results |
| Engine `lean-generic` | Prototype | `bfworker_umtest.py`: one `umtest` per state (~100 att/s on 10 workers). On run 1 (4,094 states) it gives the same outcome class as umbrute for all states, the same gt for 66 / 77 dead ones (11 are 1 gt lower: the period finder dates death from the last block change) |
| Engine `external` | Working (protocol) | any program speaking `WORKER_PROTOCOL.md`; `model.command` = its argv |
| Engine `gpu` | Placeholder | same protocol; needs `model.command` once a GPU worker exists |
| Model `command` field (worker argv override) | Working | protocol engines only |
| Run identity in the db | Working (generic driver) | `runs.params` stores run_hash, engine, worker + version, the resolved config; resume refused if the hash differs; validation compares the stored hash (pinhole.py runs: only vs the last save) |

## Per-run tools (preview group, unsaved edits included)
| Feature | Status | Notes |
|---|---|---|
| Summary: inherits from, raw space, after `new`, slots, k, run hash | Working | after `new` = exact count before prunes |
| CPU-time estimate | Partial | raw space x measured CPU ms per raw index of a results-db run (this run, else a dependency, else the latest); ignores how the prune ratio changes between runs |
| Results link: done %, flying count (tree + summary), raw-total mismatch | Working | results db read-only, reloaded on open / "Reload results db" |
| "Definition changed" warning for runs with results (hash vs last save) | Working | also lists runs that inherit the change |
| Show state (index -> codes and blocks) | Working | |
| Codes -> index (find a known state) | Working | inverse of Show state (checked against the db: flying machine `ou.pu.ou.ou.nb.ou.od.pd.ou` = 15,816,193) |
| View 3D (constant + state + trigger block) | Working | temporary litematic in the 3D viewer |
| View layout (constant + every slot as glass + trigger block) | Working | up to 4096 slots |
| Simulate (umtest, one sample, trace in the 3D viewer) | Working | max ticks = min(tmax, 300) |
| Add as test (`<problem>_<run>_<index>`) | Working | Tests tab; trigger from the config |
| Export run (standalone problem file, resolved) / Import run | Working | import copies the alphabet set (renamed on conflict) and the prunes; clears depends; records `imported_from` |
| Launch run | Working | engine check, then BF manage with the right driver (umbrute -> the problem's [launcher] script; protocol engines -> bfdriver.py) and start-run (+ run fields) filled; the user presses Start |
| Runs overview page (all runs: alphabet, new, slots, spaces, engine, done %, flying, hash, edited) | Working | double-click opens the run |

## Validation (bottom list, live)
| Check | Status |
|---|---|
| duplicate ids, extends cycles, unknown runs in depends, depends on a later run | Working |
| codes not in the alphabet set, `new` not in the alphabet, empty `new` with depends, `new` vs auto | Working |
| block states outside the model (alphabets, constant blocks), slots overlapping constant blocks | Working |
| geometry / encoding / trigger / win / record / engine kinds, trigger replayable | Working |
| engine can / cannot run the run (error, planned engines: warning); custom win hook importable; win dead/custom on umbrute (warning) | Working |
| prunes that are hypotheses [H] (info) | Working |
| launcher run fields exist | Working |
| results identity: run hash stored in the db (generic driver) or definition changed since save, db raw total vs config | Working (needs the results db) |
| level filter (errors / warnings / infos checkboxes with counts) | Working |

## Hover help
Labels, buttons, checkboxes, group titles and table headers of the four BF tabs get a tooltip for every glossary term in their text
(`ui.GLOSSARY`: gt, zt, tmax, lmax, dir, origin, encoding, slots, k, raw space, run hash, extends, depends, must_extend, prunes, P/H,
nice, memory cap, CPU quota, att/s, CPU h, WAL, ...). Option labels in BF manage show the option's help text.

## Generic driver (BF manage > driver "generic driver (bfdriver.py)")
`bfdriver.py --problem problem/<name>/problem.toml [--start-run N] [--only] [--workers N] [--chunk-sec S] [--est-sec S] [-y] [--db F] [--status]`
reads the config (no hardcoded run table): enumeration and encodings, `new` filter, trailing air, prunes (`prunes.py`), adaptive batches,
parallel protocol workers, same db schema / console / questions / Ctrl-C pause as pinhole.py (BF manage, results, extract work unchanged),
plus win rows, traces and run identity. Runs with engine umbrute are skipped (pinhole.py runs them). Protocol: `WORKER_PROTOCOL.md`
(JSON lines; a worker gets the resolved run as JSON, gets `sim` batches of states, answers outcomes). Python helper `workerlib.py`.
Checked: mock runs 1-3 (pause / resume, hooks, traces, hash refusal), lean-generic run 1 vs umbrute (above).

Safeguards (2026-12-04): one writer per database (`<db>.lock`, also taken by pinhole.py); a worker silent for `--worker-timeout`
(600 s) is killed and the run stops cleanly; fake (mock) and real results are never mixed in one database; the run hash is canonical
(order of prune / depends / new, unused win fields, trace_limit and the default placement do not change it); `model.command` uses shell quoting.

## Known limitations
- The real fast simulator is not written (by design: language open). lean-generic = umtest per state is ~10^3 slower than umbrute.
- pinhole.py does not write run_hash / engine version: its runs are checked against the last saved config only.
- Saving rewrites the file without comments (descriptions and notes belong in the fields: description, prune text, prune_note, help).
- One results-db schema (pinhole.py's: runs / chunks / special) + table traces (generic driver).
- Prunes need the pin-hole layout (vertical column, piston 2 below slot 0); other geometries run unpruned or are refused if a prune is set.

## Engine umflat-c (2026-12-05)
`problems.ENGINES["umflat-c"]`: the locked C engine (ai/flat/c/umflat) + umbrute re-checks, same pin-hole column as
umbrute (`check_umbrute` + binary built), driver pinhole.py (`--engine umflat-c`, `--check-frac`, `pinhole.py` accepts
the registry names). Launcher option default `"cpus"` = all hardware threads (BF manage). Example problem:
`problem/pinhole_c` (copy of `pinhole`, only the simulator differs, own db). Trust/limits: ai/flat/README.md.

## Engine umflat-cx (2026-12-07)
Copy of umflat-c with series C = the 45 blocks of the engine in every orientation (no air; alphabet C of problem/pinhole_c, digit order = `UMBRUTE_SERIES["C"]` = `seriesC` in BruteMain.lean = `SERC` in drv_pinhole_x.c = `ALPHA["C"]` in pinhole.py) and
`fixlen` (fixed-base-k: exactly n blocks). C binary `ai/flat/c/umpinhole_x` (drv_pinhole_x.c); umbrute re-checks as in umflat-c. umflat-c itself refuses series C.
`pinhole.py --engine umflat-cx` (runs 9-10: heights 1..2, exactly 3; no prunes). Run 10 finds 8 flying machines (`ob_u.pi_X.ob_u`, `ob_u.sp_X.ob_u`, X = n/e/s/w, p=11, v=0,1,0; umbrute-confirmed).

## Geometry cube + engine umcube-c (2026-12-07, problem/cubic_force)
Geometry `cube` (`bruteforce/cube.py`, fields `size`, `count`; encoding "shapes" so the shapes plumbing is reused): `count` blocks in ANY cells of a size^3 cube
(not nec. connected), centred in the world box; each cell one of the run's codes (no air in the alphabet: exactly N blocks); trigger `{ kind = "update", at = "piston" }`
= one update to one piston, the piston is part of the state. Index = ((placement * K^N + labelling) * N + t); `cube.Table` (Python) and `ai/flat/c/drv_cube.c` (C, `umcube`)
decode it the same way (checked on 300 random states of N = 3, 4 against `umcube ... S idx`). Engine `umcube-c` (worker `bfworker_cube.py`, driver bfdriver, range mode,
Lean umtest re-checks like umshapes-c). Native prunes [H] (all four always on, byte 255): `interaction_range` (every block has another within Manhattan 4),
`two_ns_pistons` (>= 2 pistons facing north/south), `power_source` (>= 1 observer / redstone block), `piston_reach` (a piston within reach of a source: redstone block <= 2,
observer <= 3 Manhattan; a superset of the powering geometry). Problem `cubic_force` (redone 2026-12-07, db cleared): run N = N blocks; block set = the C runner's without honey / note blocks, ONE terracotta and ONE trapdoor orientation (K = 25 codes).
2026-12-08: two more native prunes [H] `translation` (bounding box touches x/y/z = 0; start centred by bounding box; engine translation invariance checked on 60k random states, 0 mismatches)
and `updated_powered` (the updated piston is powered at the start: engine pistonSignal in C; else byte 255 instead of a simulated byte 1; implies >= 1 redstone block); labellings are
enumerated depth-first with feasibility cuts (>= 2 N/S pistons, >= 1 redstone block), so subtrees are skipped: about 5x faster per thread on run-4 ranges, 0 violations vs the previous binary on 3.75e8 indices.
Changing the prune list changes the run hash: an older cubic_force.sqlite3 must be deleted. Runs 1-10 are defined; runs 7-10 are prepared only (raw space >= 2^63: the flat index overflows, the engine check refuses them until a smarter index exists).
Run 3 = 1.95e9 raw indices, run 4 = 9.9e11, run 5 = 3.7e14, run 6 = 1.1e17.

### Engine umcube-memo-c (2026-12-08, problem/cubic_force_memo, own db shapes/cubic_force_memo.sqlite3)
Same problem, prunes, index space, worker (`bfworker_cube.py --variant memo`) and Lean re-checks as umcube-c; binary `umcube_memo` = `ai/flat/c/drv_cube_memo.c` on `ai/flat/c/engine_memo/`
(a COPY of the locked engine whose only change is the access recording: `cget` / `cmut` OR a per-cell bit into `St.rd`; `check_memo_split.sh` verifies that, build.sh runs it).
**Exact memo, not a prune (no case is skipped, output byte-identical):** a simulation is a deterministic function of the start cells it accesses (reads or writes). Two states of the SAME
placement, same updated piston t, same codes on the accessed blocks run the same trace, so a finished DEAD result (byte < 240) is cached under (t, accessed mask, codes of the accessed
blocks) and answers every later such leaf (cache per placement; per t a hash table + a most-recently-hit list of masks; non-dead results are always simulated, so every flying / loop /
undecided / out-of-world byte still comes from a real run and from the Lean re-check). Sparse chunk bytes are unchanged.
Measured (2026-12-08): 1.49M sims of 26 sampled N = 6 windows + 63k of N = 5: output byte-identical to umcube-c and to the same binary with the cache off (mode P), mode Y (every hit
re-simulated and compared) 0 violations; the cache answers 61-94% of the leaves of a window (79-87% in a whole-placement analysis), 1.5-1.9x faster per window. Full run 5 into a scratch db:
118,228,485 sims, same hist, same 12 flying machines, identical index/byte digest (every stored index and byte) as the umcube-c db. Modes: Q/J memo on, P memo off, Y verify, R research (one line "idx byte gt accessed-mask" per sim).
Lemma behind it [H, engine semantics]: a block never accessed in a trace stays put and was never moved onto, so the state is not flying (a stationary block cannot be part of a shifted repeat);
hence flying => every start block accessed. 86% (N = 6) / 92% (N = 5) of the simulated states have an unread block (a "ballast variant" of a smaller state), only 8-14% have all blocks accessed.

## World box, block budget, geometry shapes, range mode (2026-12-05)
- `world = { size = [x,y,z], at = [x,y,z] }` (defaults or per run; BF problems: "world box"): blocks must stay in [origin + at, origin + at + size);
  leaving it ends the state with outcome `out_of_world` (put a code for it in [results].codes, e.g. 249). Only umshapes-c enforces it
  (other engines refuse runs that set it). A run cannot remove a box its defaults set (tables merge key by key): give it a bigger one.
- `budget = { code = n, ... }` (BF problems: "budget (max blocks)", one box per alphabet code, "no limit" = absent): at most n blocks of
  that code in a state. Column/cells geometries: the generic driver skips other states. Geometry shapes: the blocks to place.
- Geometry `shapes` (`bruteforce/shapes.py`, fields components / gap / sizes): free 3D placements, see the module doc for the exact
  generator (sections = sub-budgets, polycubes, linked components, labellings, piston facings, updated piston). Trigger
  `{ kind = "update", at = "piston" }` = the updated piston is part of the state (Problem.state_cfg gives the per-state trigger to the
  tools: Show state, View 3D, Simulate, Add as test, BF results / extract replays). Codes of a state: `xyz<code>[/facing]` tokens + `T<k>`.
  Tables are cached in bruteforce/shape_tables/ (git-ignored, rebuilt on demand in < 5 s for one component; components >= 2:
  `python3 bruteforce/shapes.py --gen problem.toml RUN`, slow).
- `geometry.facings` (shapes, BF problems "piston facings"): the facings a piston may take (absent = all 6). Native prunes of a range
  engine are listed in `prunes.NATIVE` (umshapes-c: `mixed_facing`); pruned bytes (255) are never sent to the Lean re-check.
- Engine `umshapes-c` (range mode, WORKER_PROTOCOL.md): native C decodes + simulates whole ranges; bfdriver re-runs on Lean umtest every
  notable byte and `--check-frac` (default 1e-6) of the rest, keeps Lean's outcome, logs differences (CRITICAL, table cmismatch).
- Example: `problem/two_way_44` (is the 8-block engine of case 44 minimal?): runs 11-14 = type A (one polycube), one block fewer
  than 44 of slime / redstone block / piston / sticky piston. 2026-12-06 (user): pistons north/south only (`geometry.facings`) + prune
  `mixed_facing` [H] (native: not all pistons the same way; also drops 0/1-piston states) -> 2.9e9 raw indices in all (was 1.9e11),
  ~15 min on 12 threads [H estimate]. Runs 15-18 (2026-12-06, user) = 11-14 with east facings too (north/south/east, prune kept):
  1.3e10 raw indices (they include the states of 11-14 again). Speed after the driver fix (numpy per-chunk work): ~10M att/s. Start: BF problems
  -> two_way_44 -> run -> Launch run (BF manage, bfdriver). Positive control: `ai/flat/c/check_shapes.py` (44's tick-6 phase is flying).
- **FLAGGED ASSUMPTION (shown as a validator warning on every shapes run):** pistons START RETRACTED, the start state is static and
  placed silently, and the only action is one update to one piston. A machine that never passes through such a phase is not searched.
- **HALTED (2026-12-05, user): components >= 2 (types B..G).** The generator exists (shapes.py, linking rule confirmed by the user) but
  type B alone is ~2.4e12 states per run: they need heavy pruning first and are not designed; no such runs in two_way_44.

### Lazy search runner lazyrun.py (2026-12-08, not a GUI problem yet)
`python3 lazyrun.py N [--workers 12] [--budget 1000000] [--thr 249] [--out DIR]` runs `flat/c/umcube_lazy` (mode Y, persistent workers, work splitting) for the cubic_force problem: it enumerates the
placements by running the engine on a partial state instead of walking the index space (see `flat/README.md`, "umcube_lazy / lazyrun.py"). It does NOT use the chunk / sqlite machinery: output is `DIR/states.txt` + `stats.json`;
`lazyreport.py N DIR` lists the flying orbits, `lazycheck.py` self-tests. Speeds are reported per CPU-second with the system CPU busy percentage. N=6 takes about 14 min on 12 threads (6 cores). Ideas: `flat/IDEAS_lazy.md`.

## BF post analysis tab (2026-12-08)
Tab `BF post analysis` (`posttab.py`, Qt-free core `postanalysis.py`, C runner `ai/flat/c/umpost` = `drv_post.c` on the unmodified engine).
Pick a problem / db, select results with the BF results filters (only the count is shown), Analyse: the selection collapses into irreducible
equivalence classes. Every block set is simulated with EVERY trigger (update to each block, fire of each observer, 1-gt redstone-block pulse in
each air cell next to it); behaviour = (period, displacement per period), pre-period ignored. Same blocks + different trigger + same behaviour = one node.
- Removal: a block whose removal keeps the behaviour (some trigger) is useless -> edge to the smaller node (followed until irreducible).
- Replacement: each block replaced by every other code (shapes: every facing too); same behaviour -> same class (one step), representative = most sandstone.
- Same-cycle merge (checkbox): irreducible nodes whose runs reach the same periodic cycle (one passes through the other's state after a pre-period) merge; exact (cycle id = smallest state hash of the cycle, mirror images included for cube).
A result can be in several classes. Classes table: double-click = replay the representative; dropdown = the class's original results (replay).
Saved per selection in `<db folder>/post/<db>__<hash>.json` (reopen with "Open saved"). Headless: `python3 postanalysis.py problem.toml RUN [--save]`.
Geometries `cube` and `shapes` (two_way_44); the Lean runner is not implemented. Assumes the search's symmetries [H]: cube = translation + east-west mirror (north-south only with the "merge N-S mirror" option: not exact for fire / pulse starts, see the lazy-search section), shapes = translation only.
cubic_force_lazy run 6: 1,467 results -> 17 classes (2 big five-block classes hold 867 / 612 results), 9 s wall; two_way_44 run 19: 2,240 results -> 24 classes (9 s), run 5 of cubic_force_lazy: 12 -> 2.

### Right-click actions and slideshow (2026-12-08)
BF post analysis classes table (multi-select): Copy representative tower code(s), Add representative(s) as test(s) (name `<problem>_post_<n>b_p<period>_<hash>`, the representative's first flying trigger), Slideshow.
BF results table: new entry "Slideshow of the selected". Slideshow (`slideshow.py`): ONE window with the 3D viewer embedded; each item's trace is loaded into the same viewer
(`Viewer3D.load_trace`), so no new windows and no focus problems. Left / Right (or Up / Down) = previous / next item (wraps); neighbours are replayed in advance (umtest, nice 10).
The viewer's own Left / Right tick stepping is disabled there (use its timeline bar). No application-wide event filter (it crashed inside QtWebEngine).

### Lazy search from the GUI, fire roots, mirror finding (2026-12-08)
Problem `cubic_force_lazy` now has a `[launcher]` (BF manage, script driver = `lazyrun.py --start-run R --workers W --db DB`): runs 5, 6 = piston-update roots (the Run 5 / 6 results are already in the db),
**run 7 = N=6 with OBSERVER-FIRE roots** (trigger `{ kind = "fire", at = "observer" }`, prune `updated_powered` dropped: no redstone block needed; contains the 10gt engine). Engine `umcube-lazy` (driver: script).
The search stores its flying machines (one per mirror orbit; period / displacement from umpost) in the db when it FINISHES, and as a PARTIAL run (done % = share of the expected engine runs) every minute and when it is stopped (Ctrl-C / Stop); a new start begins from scratch and replaces the rows (no resume). Progress line every 2 s (bar, runs, rate, threads busy, flying so far, tasks, ETA).
Estimated run 7: ~7.5e9 engine runs, ~45,000 CPU-s, about 1 h on 12 threads [H: scaled from N=5 fire / update ratios 3.6x runs, 4.7x CPU].
FINDING: the north-south mirror is NOT an engine symmetry for fire / pulse starts (known flying sets of run 6: fire and pulse flying sets differ in 262 of 1041 sets under it; update starts: 0 of 1041; east-west: 0 of 1041 for all three; translation: 0 of 1041).
So fire runs use the east-west mirror rule only (LSYMZ off in drv_cube_memo.c: ~1.5x the runs), their stored orbits merge only east-west images, and BF post analysis merges east-west images only
(checkbox "merge N-S mirror" = the old behaviour, exact only for update starts). Run 6 (update roots) is not affected. umcube_lazy rebuilt: update-root output identical (N=5 stats identical).

Resume: `lazy_N<N>/checkpoint.json` (every minute and on stop) lets a new start continue where the search was (`--fresh` starts over). Only the flying state lines are kept in memory (run 7 records >30 M states; scanning them in Python starved the workers).
FINDING (repeat detection) [H, measured]: the engine's cycle test (`takeSnap`, locked `engine/umrun.h`) ignores what a moving piston carries (`BE.moved`, also `cached`, `source`, `progressO`), so a few "flying machines" are false cycles (run 7 example `010pi_s.001sl.011sl.021ob_s.002sp_n.012ob_u`, fire `021ob_s`: reported period 11, really moves 1 block and stops).
Checked with a patched scratch build and then with the Lean model: `leancheck.py problem.toml [--runs 5,6,7] [--dry]` replays every flagged flying machine (special rows, code 250) with umtest (220 / 400 ticks), accepts only a period with displacement repeating >= 3 times and updates the rows (confirmed: info gets p, t0, v, cycles; others: code 251 / dead gt / 252 / 253 and `NOT flying in the Lean model`). Result: 2,761 of 2,763 confirmed, 2 false cycles in run 7 (details in ai/flat/README.md).
