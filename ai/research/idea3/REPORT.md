# Idea 3: shadow lemma + local model (computation only, no Lean)
Files: model.py (2D resolver-faithful push model), run.py (state-graph + max-mean-cycle by value iteration), results.txt.

## 1. Shadow lemma (engine terms)
Let p push along f at tick t (pusher p, head at p+f, line L pushed to +f). Then during [t,t+2]:
 (a) p and every block of L are locked (busy 3): immovable, cannot act (extended piston isPushable=false, PistonBaseBlock :250-252;
     moving blocks are MOVING_PISTON, destroySpeed -1, so isPushable=false, resolver :145-147 makes any forward line through them FAIL).
 (b) the head cell p+f is a non-pushable piston head: a line along f starting at/through p+f fails.
 (c) So a block a at p-f cannot be pushed along f in [t,t+2]: its forward line hits p (locked/extended) -> resolve() false. If a is
     pushed first (before p acts, same tick) then p becomes part of a's line (p not busy yet) and p's own push is then illegal (busy).
 (d) A piston q can get "in front of" p only by being pushed into p+f (occupied by head: fails) or a 0-tick/pulse trick (outside the model).
Checks vs sources_pistons.txt: pusher excluded from its own line (:86, pos==pistonPos break/fail); POPPED etc irrelevant; the 12 cap
counts blocks in toPush (:154); slime branching only perpendicular (:180). Caveats: (i) "busy 3" is Myren's abstraction; real retract
timing depends on the clock, and head lock lasts through retract. (ii) A line may include p-f if sticky (slime) is NOT possible
because back-chain breaks at pistonPos, but a slime next to p side-branches may drag p-f along sideways, not along f.
(iii) Idea-IDEAS.md's "each block pushed once in 3 ticks" is already Myren's busy axiom; the shadow adds only: pusher AND block behind it
share the 3-tick window, i.e. a pushed along f needs p not acting. This is a constraint on PAIRS (p, p-f), not on single blocks.

## 2. Models
2D grid, pieces: P (push-only piston, facing +-x/+-y), T (sticky: push, or pull block at p+2f to p+f, RELAXED: pull needs no prior
extend), B plain, S slime. Resolver copied from Java (12 cap, back-chain, branches). Any subset of unlocked pistons acts per tick
(sequential, index order). Normalised states (translation), bounding box WxH, reward = d(sum x)/N. Exact value iteration (K=240).
Results (blocks/tick of centroid; Myren 4/13=0.3077; 80/13 b/s=6.15):
 - push-only P/B/S, N<=4, box<=4x3 (276k states): speed 0 (no pure-push translator found; 1D: rear block can never move).
 - with sticky T (pull relaxed): N=3, box 5x3: 0.1625 (=3.25 b/s, 0.53 of Myren); N=4, boxes 5x2, 6x2: same 0.1625.
   N=3..4 do not beat 0.1625: more pieces just idle. Binding: 3-tick busy of the sticky piston + its slime carrier, not the 12 cap.
 - Caveat: boxes are tiny (width<=6, height<=3), N<=4: says nothing about large machines (12-block lines need N>=13).

## 3. Verdict
Geometry clearly costs a lot for SMALL machines (0.53 of Myren, margin ~0.145 blocks/tick) but this is a finite-size effect;
the cap-12 term cannot even be exercised with N<=4. No evidence yet that geometry forces a uniform margin for large C.
Binding constraint found: pusher+neighbour lock overlap (shadow) -> each piston effectively moves <= 1 block per 6 ticks in the
best 3-piece cycle (0.1625*... consistent with idea 8's 1/6 per tick for rows: 0.1667 upper value iteration drift shows 1/6 limit).
Interesting: hist/K estimates give 1/6=0.1667 as asymptotic transient, exact cycle mean 0.1625=13/80 (cycle length 80?) - NOT verified,
value-iteration rate over K=240 window only; extract the actual cycle before trusting.

## 4. Lean-checkable certificate shape
Row/2D LP dual: weights w(cell-state) on local space-time windows (pusher, its back neighbour, front neighbour, 3 ticks) such that
every legal action pays >= 1 unit of "idle" and sum of weights <= T*C; check by `decide` on the finite window table (local
configurations <= few thousand). Needs an axiom "local window legality" = shadow lemma (c) stated on Act/positions: new fields
pusher position + direction in Act (current Myren Act has no geometry).

## 5. Pitfalls
- Sequential in-tick order is arbitrary; real order is hash/event order (HashOrder.lean). Relaxed pull makes results an upper bound.
- Pushed blocks locked for 3 ticks is stronger than Myren's (counts pushed as busy) - fine, matches MyrenProof.
- Boundedness (box) acts as extra constraint: speeds are lower bounds for the true optimum, NOT upper bounds. A certificate
  needs the LP (upper bound), not this enumeration.
- Idle-subset enumeration blows up ~ 5^N * cells; N=5 box 5x3 exceeded 10 min.
