/-
  UM.Speed.ShadowPlan : STATEMENTS ONLY (Props to be proved; no axioms, nothing assumed) for the shadow / rear
  case split.  Moves of one block-event phase are read from the ghost log of the run a → b.
  Case split for a non-empty move by pusher p along s at tick t:
    (A) the cell behind the pusher, p - s, holds a real block  →  that block is not moved along s at t, t+1, t+2
        (Shadow) : 3 forced idle block-ticks for this move;
    (B) nothing behind the pusher  →  p is on the rear of its row and must itself be moved along s later.
  Rear blocks (nothing real behind them along s) can only be moved along s by:
    (R1) a sticky neighbour (slime/honey) in the moved structure, or
    (R2) a PULL by a sticky piston in front of them (pulled block at q, piston at q + 2s).
  So "no slime/honey" does NOT follow; what follows is: every rear-block motion is a slime-branch or a pull.
-/
import UM.Speed.Defs

namespace UM.Speed
open UM

/-- a block moved along s in the run a → b: a non-source moving BE created at dest d (= q + s) whose motion is s. -/
def MovedAlong (a b : St) (q : Pos) (s : Dir) : Prop :=
  ∃ new, b.log = new ++ a.log ∧ ∃ id, Change.newBE id ∈ new ∧ ∃ be, b.bes[id]? = some be ∧
    be.source = false ∧ be.pos = q.rel s ∧ (if be.extending then be.dir else be.dir.opp) = s

/-- a non-empty move by the piston at p along s (an extension pushing its arm block, or a sticky pull). -/
def MoveBy (a b : St) (p : Pos) (s : Dir) : Prop :=
  (MovedAlong a b (p.rel s) s ∧ (a.world p).btype ≠ .air) ∨      -- extension: arm block p+s pushed
  (MovedAlong a b (p.rel s.opp 2) s ∧ (a.world p).btype ≠ .air)   -- pull: block at p+2f moved to p+f, s = -f

/-- [Shadow] (case A): during the three block-event phases t, t+1, t+2 the block behind a pusher is not moved
    along the push direction.  `run k` = state after k more ticks (to be instantiated with ReachNZT). -/
def ShadowLemma : Prop :=
  ∀ (a b : St) (p : Pos) (s : Dir), Inv a → MoveBy a b p s → a.view.real (p.rel s.opp) = true →
    ¬ MovedAlong a b (p.rel s.opp) s
    -- + the same for the next two block-event phases (needs the 3-tick window: p stays extended / moving)

/-- [Rear] (case B): a moved block with nothing real behind it was moved by a slime/honey branch or pulled. -/
def RearLemma : Prop :=
  ∀ (a b : St) (q : Pos) (s : Dir), Inv a → MovedAlong a b q s → a.view.real (q.rel s.opp) = false →
    (∃ d, d ≠ s ∧ d ≠ s.opp ∧ ((a.world (q.rel d)) = .slime ∨ (a.world (q.rel d)) = .honey)) ∨   -- (R1)
    ((a.world q) = .slime ∨ (a.world q) = .honey) ∨                                            -- (R1) itself sticky
    (∃ p, p = q.rel s 2 ∧ MoveBy a b p s)                                                      -- (R2) pulled

/-! ## Rear pulls without slime: the 6-tick gap (case R2 refined)
  A rear block A at q (nothing behind along s, no slime/honey contact) is advanced only by a pull from a sticky
  piston at q + 2s facing -s whose head sits at q + s.  After that pull A is at q + s and the puller's base occupies
  q + 2s (moving until it lands).  The next pull of A needs a head at q + 2s, so q + 2s must be vacated first:
    (G1) the puller is pushed FORWARD (along s): it cannot extend again until it lands (+3), then extend/retract
         (+0, instant retract allowed, not a 0-tick)  ⇒ A's two advances are ≥ 6 ticks apart  (half speed), or
    (G2) the block at q + 2s is moved SIDEWAYS (direction ⊥ s): a move that contributes nothing to v
         (extra pushed block beyond C·|v|, i.e. lost push capacity).
  RearPullGap states this; it is the "decision split" lemma. -/

/-- a block moved in a direction ⊥ s out of cell c, somewhere in the run a → b (read from the log). -/
def SideMoveFrom (a b : St) (c : Pos) (s : Dir) : Prop :=
  ∃ new, b.log = new ++ a.log ∧ ∃ id, Change.newBE id ∈ new ∧ ∃ be, b.bes[id]? = some be ∧
    be.source = false ∧ (be.dir.axis ≠ s.axis) ∧ be.pos = c.rel (if be.extending then be.dir else be.dir.opp)

/-- rear block with no slime/honey contact. -/
def BareRear (a : St) (q : Pos) (s : Dir) : Prop :=
  a.view.real (q.rel s.opp) = false ∧ (a.world q ≠ .slime ∧ a.world q ≠ .honey) ∧
  ∀ d, a.world (q.rel d) ≠ .slime ∧ a.world (q.rel d) ≠ .honey

/-- [RearPullGap] two successive advances of a bare rear block (ticks x→x1 and y→y1, k ticks in between)
    are ≥ 6 ticks apart, unless the cell in front of its new position was emptied sideways in between. -/
def RearPullGap : Prop :=
  ∀ (x x1 y y1 : St) (q : Pos) (s : Dir) (k : Nat),
    StepNZT x x1 → ReachNZT k x1 y → StepNZT y y1 →
    BareRear x q s → MovedAlong x x1 q s →
    BareRear y (q.rel s) s → MovedAlong y y1 (q.rel s) s →
    6 ≤ k + 1 ∨ SideMoveFrom x1 y ((q.rel s).rel s 1) s

end UM.Speed

namespace UM.Speed
open UM

/-- no slime/honey anywhere in a box-free sense: the world contains no sticky block. -/
def SlimeFree (s : St) : Prop := ∀ p, s.world p ≠ .slime ∧ s.world p ≠ .honey

/-- [PullOne] in a slime-free world a successful pull (resolver with extending = false) moves at most one block:
    the block at p + 2·dir (the cell in front of it, p + dir, is the piston's head cell, made air by armToAir). -/
def PullOne : Prop :=
  ∀ (s : St) (p : Pos) (dir : Dir) (r : RSt), SlimeFree s → (s.world (p.rel dir)).isAir = true →
    resolve s p dir false = some (true, r) → r.toPush = [] ∨ r.toPush = [p.rel dir 2]

end UM.Speed
