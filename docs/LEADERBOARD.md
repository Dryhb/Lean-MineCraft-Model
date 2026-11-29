# Flying-machine leaderboard

Fastest machines verified on the model, next to the best proved upper bound. Speed in blocks per second (20 game
ticks per second). Submit new machines as described in `CONTRIBUTING.md`.

## Proved upper bound
[Myren](https://www.reddit.com/r/redstone/comments/n74fh3/comment/gxbe25t/?context=3): 80/13 ≈ **6.15 b/s** for every valid machine without 0-tick placements (`speed_bound` [P]). Sharper bounds for
classes of machines: `docs/BEST_BOUNDS.md`.

## Verified machines
| machine | blocks | sources | direction | period | speed | 0-tick | verification |
|---|---|---|---|---|---|---|---|
| classic 2-piston fm | 2 sticky pistons, 2 slime, 2 observers (C = 6) | 2 observers | horizontal | 10 gt | 2.0 b/s | yes (1 per period) | `f42_flying_machine` [P] (ModelFacts) |
| 1-redstone-block climber | 3 pistons, 2 slime (C = 6) | 1 redstone block | vertical (up) | 9 gt | 2.22 b/s | no | `f_one_rs_fm` [P on a box] (OneSourceFM), in game (test 30) |

Note: the classic 2-piston machine uses one 0-tick per period, so it is outside the scope of `speed_bound`.
