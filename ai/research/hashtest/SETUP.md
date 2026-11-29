# HashMap-order test (ASSUMPTIONS L1)

Same contraption at two absolute positions; the order of the two vacated cells in `deleteAfterMove` (java.util.HashMap,
key hash = (y + z*31)*31 + x, spread h^(h>>>16), 3 puts => capacity 16, bucket = spread & 15) decides which observer
ticks first, hence which of two conflicting pistons wins. Files: `start.litematic`, `search.py` (hash reproduction),
`mk.py` (writes start + predicted ends), `lean/UM/HashTest.lean` (engine check, run `lake env lean UM/HashTest.lean`).

## Blocks (relative to min corner; x east, y up, z south). Air elsewhere.
| rel | block |
|---|---|
| (1,0,1) | piston facing=east extended=false (main) |
| (2,0,1) | slime_block |
| (2,0,0), (2,0,2) | sandstone (glued to the slime; will be vacated) |
| (1,0,0), (1,0,2) | observer facing=east (watch the two sandstone cells; back faces (0,0,0)/(0,0,2)) |
| (0,0,0) | piston facing=south (B), powered by observer (1,0,0) |
| (0,0,2) | piston facing=north (A), powered by observer (1,0,2) |
| (0,0,1) | sandstone (X, between A and B) |

Trigger: place a redstone_block at rel (1,1,1) (on top of the main piston). Wait >= 20 ticks.
Mechanism: main piston pushes slime + 2 sandstone east. Vacated cells (2,0,0),(2,0,2) get shape updates in hash
order; the first observer ticks first, its piston extends first, pushes X and the other piston one cell away, the other
piston then fails. Observers are not adjacent to the slime, so they are not dragged.

## World positions (min corner)
- P1 = (0, 64, 0): buckets (2,0,0)=2 < (2,0,2)=4 -> observer z=0 first -> B (south) wins.
- P2 = (12, 64, 0): buckets (2,0,0)=14 > (2,0,2)=0 -> observer z=2 first -> A (north) wins.
(Cells absolute: P1 (2,64,0),(2,64,2); P2 (14,64,0),(14,64,2).)

## Predicted end states (relative to each min corner; redstone block stays, pistons retracted, observers unpowered)
Common: main piston (1,0,1) extended, redstone_block (1,1,1), piston_head east (2,0,1), sandstone (3,0,0), slime (3,0,1),
sandstone (3,0,2), observers (1,0,0),(1,0,2) facing east powered=false.
- P1: piston south (0,0,0), sandstone (0,0,2), piston north (0,0,3).  (B pushed X and A one step south: z+1)
- P2: piston south (0,0,-1), sandstone (0,0,0), piston north (0,0,2).  (A pushed X and B one step north: z-1)
Lean (HashTest.lean) agrees at 20 and 40 ticks, no OOS. Intermediate pistons may show moving_piston; end is after ~7 ticks.

## In game
1. Build / paste `start.litematic` with min corner at P1 (Litematica: load, set placement origin to 0,64,0, materials, build).
   Check no redstone block, no pending updates.
2. Place a redstone_block at (1,65,1) (rel (1,1,1)). Wait ~2 s. Save the area (include one block margin, z -1..3, x 0..3) as `end_p1.litematic`.
3. Repeat at P2 = (12,64,0) -> `end_p2.litematic` (clean area: make sure nothing else is within a few blocks; both builds can coexist, 12 apart in x).
4. Bench: GUI "Add test" twice (or copy to `testing/cases/hash_p1/{start,end}.litematic`, same start for both) with
   `scenario.json` = `{"name":"hash_p1","triggers":[{"x":1,"y":1,"z":1,"block":"redstone_block"}],"max_ticks":20,"origin":[0,64,0]}`
   and for p2 `"origin":[12,64,0]`. `python3 testing/run_case.py hash_p1`. Both `valid` confirms L1; if the observed
   winners are swapped/equal, the HashMap order assumption (or Vec3i.hashCode) is wrong.
   Predicted end litematics: `end_o1.litematic` (P1), `end_o2.litematic` (P2) (verified `valid` in the bench; the P1 end vs P2 origin gives `nomatch`).
