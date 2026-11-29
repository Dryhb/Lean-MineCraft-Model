# Best speed bounds (tracking)

Tags: [P] proved in Lean, [P'] proved (English is a far rewording), [H] not proved.
Notation: C real blocks, n pistons, m = C − n non-pistons, r rows (lines parallel to the travel direction),
v displacement per period T. All bounds: valid flying machine, no 0-tick (`ValidFMI Inv3'` / `ValidAx`).
Speed in blocks per game tick = |v|₁/T; b/s = 20·|v|₁/T. Myren: 4/13 b/gt = 80/13 b/s ([Myren's argument](https://www.reddit.com/r/redstone/comments/n74fh3/comment/gxbe25t/?context=3)).

## Machines with slime (general)
| bound | statement | status | Lean |
|---|---|---|---|
| Myren | 13|v| ≤ 4T | [P] | `speed_bound` (Final) |
| density | |v|(C + 12n) ≤ 4nT ⇔ |v|(13C − 12m) ≤ 4(C − m)T | [P] | `densityBound3'`, `densityBound_m` (SlimeFreeDens) |
| power (m ≥ 1 given) | |v|(13C − 12) ≤ 4(C − 1)T | [P] | `powerBoundNP` |
| front piston ⇒ m ≥ 1 witness | a non-empty push by the frontmost piston moves the block in front, a non-piston | [P] | `front_push_first` |
| no-piston machine | a machine with no piston (world and carried) does not move | [P] | `noPiston_static` (NoPiston) |
| a row without a piston moves ⇒ 2 non-pistons at that event | moved non-piston q + slime/honey in a neighbouring row | [P] | `pistonFreeRow_two` (SideRows) |
| m ≥ 2 | |v|(13C − 24) ≤ 4(C − 2)T | [P] given m ≥ 2 | `twoNonPiston_bound` |
| piston-free row ⇒ m ≥ 2 | counts constant at tick boundaries `counts_const` [P], two non-pistons at a tick boundary ⇒ m ≥ 2 at start `two_lift` [P]; ASSUMED: the moved block and its neighbouring slime are machine blocks present at that tick start | [P] from that assumption | `pistonFreeRow_bound` |
| front + piston-free row (slime) | front block f ≠ row block q ≠ slime y; if also y ≠ f: m ≥ 3, |v|(13C − 36) ≤ 4(C − 3)T; if y = f (front block is that slime): m ≥ 2 | [P] from the same machine-block assumption | `frontRow_bound`, `front_ne_rowblock`, `many_lift` |
| useful pistons face ±d | axis-only event: an extension that moves something faces d or −d; a sticky pull is quiet or moves something only facing along d's axis | [P] | `ext_facing_pm`, `pull_facing` (Facing) |
| fm needs ≥ 2 pistons | all pistons (world + heap) at one cell ⇒ v = 0 | [P] | `onePiston_static` (OneP, InvOneP) |
| piston-free row ⇒ m ≥ 2, NO assumption | axis-only machine, a row with a real block and no piston ⇒ slime/honey in a neighbouring row at the start ⇒ |v|(13C − 24) ≤ 4(C − 2)T | [P] | `pistonFreeRow_final` (Lift2Ph2; `frozenPh2`, `frozenTick`) |
| piston-free rows combined | + D distinct real non-pistons at the start (e.g. one block per piston-free row, u rows): m ≥ max(2, u), |v|(13C − 12M) ≤ 4(C − M)T, M = max(2, u) | [P] | `pistonFreeRows_combined` (Combine) |
| + front block | front block of the frontmost pusher adds 1 (≠ row blocks; may equal the slime) | [H] until lifted to the start state | (`frontRow_bound` needs the assumption) |
| power, unconditional | same, for every machine | [P] from [H] `PistonOnlyStep`, `UnpoweredStep` | `powerBound3'_tracked` (NonPiston) |
| strict | 13|v| < 4T for every moving machine | [P] from the same [H] | `strictBound3'_tracked` |
| useless pistons as m | |v|(C + 12·n_M) ≤ 4·n_M·T, n_M = pistons in the orbit closure of the acting ones | [H] (design, see below) | — |

Gain over Myren from m non-pistons: relative m/(13C − 12m) [P] (arithmetic of the density bound).

## Slime-free machines whose moves are all along the travel axis
| bound | statement | status | Lean |
|---|---|---|---|
| rows | |v|(13C + 11r) ≤ 4CT | [P] | `slimeFreeBound` |
| rows + density | |v|(C + 12n + 11r) ≤ 4nT | [P] | `slimeFreeDensBound` |
| rows + m | |v|(13C − 12m + 11r) ≤ 4(C − m)T | [P] | `slimeFreeDensBound_m` |
| rows + m ≥ 1 | |v|(13C − 12 + 11r) ≤ 4(C − 1)T | [P] from [H] `PistonOnlyStep`, `UnpoweredStep` | `slimeFreeDens_tracked` |
| frontmost-piston cases F1 F2 B1 B2 S | | [P] | `front_cases` (RowCases) |
| cargo ⇒ m + 1 | bound with m + 1 if the glass swap is valid | [P] from [H] `CargoSwap` | `cargo_gain` |

## Open ideas
- Useless pistons (identity tracking): [H]. Subtlety: pistons may exchange roles over a period, so the set of pistons
  that act in one period need not return to itself shifted by v; the sound class is its orbit closure.
- Pull-fronted rows (b): additive +11·r_f per period [H].
- One-row horizontal machines cannot move: core [P] `oneRow_core`, power lemma [P] `oneRow_power`, engine theorem
  `oneRow_static` [P] from the tracked bridge `OneRowBridge` [H] (OneRow.lean). Event part of the bridge: `oneRow_ray` [P]
  (every block a piston moves is on its facing ray: pushers move only blocks ahead, pullers only blocks on their facing side). So every moving horizontal machine with
  axis-only moves has ≥ 2 rows [P from H].
- Side-most / piston-free rows (slime machines): ENTRY RULE [P] `entry_row` (Entry.lean): a moved block off the
  piston's push line lies in a row next to a slime/honey block (neighbouring row). The period-level count below is [H]. A sticky row touches ≤ 4 rows,
  so #sticky ≥ (r − r_p)/4 with r_p ≤ n rows holding a piston. Universal m ≥ 2 would follow if a piston-free row
  exists (sticky + power source); open when every row holds a piston.
- One redstone block as the only source: a VERTICAL fm exists (`f_one_rs_fm`, [P] on a box; confirmed in game, test 30). Horizontal: open [H], paused (research/ITEM3_ONE_SOURCE.md).

## Home page table (best bound per category; read by ai/tools/make_home.py → docs/index.html)
Columns: hypothesis (English) | bound | speed in b/s | status | Lean name. First row = best bound with slime (highlighted),
last row = Myren reminder. Myren's argument: https://www.reddit.com/r/redstone/comments/n74fh3/comment/gxbe25t/?context=3
<!-- HOME:BEGIN -->
| any machine (slime allowed), m non-pistons | \|v\|(13C − 12m) ≤ 4(C − m)T | 80(C − m)/(13C − 12m) | [P] | densityBound_m |
| axis-only, some row with a block but no piston (slime allowed) | m ≥ max(2, u), u = such rows | 80(C − M)/(13C − 12M), M = max(2, u, m) | [P] | pistonFreeRows_combined |
| slime-free, axis-only, r rows | \|v\|(13C − 12m + 11r) ≤ 4(C − m)T | 80(C − m)/(13C − 12m + 11r) | [P] | slimeFreeDensBound_m |
| every moving machine (tracked hypotheses) | 13\|v\| < 4T, m ≥ 1 | 80(C − 1)/(13C − 12) | [H] PistonOnlyStep, UnpoweredStep | strictBound3'_tracked |
| none (Myren) | 13\|v\| ≤ 4T | 80/13 ≈ 6.15 | [P] | speed_bound |
<!-- HOME:END -->
