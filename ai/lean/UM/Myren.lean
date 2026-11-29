/-
  UM.Myren : Myren's push-limit speed bound (myren_proof.txt), made rigorous on an abstract "push trace".

  A push trace records C blocks with positions at every game tick and a list of piston actions.
  Its axioms are exactly Myren's assumptions, stated per game tick:
   * (limit)   an action pushes at most 12 blocks, without repetition, and its pusher is not one of them;
   * (move)    a block's position changes from tick t to t+1 by at most (number of actions at tick t
               that push it) steps in the l1 norm  (Assumption 2: blocks move only when pushed, 1 step per push);
   * (busy)    two different actions in which the same block takes part (as pushed block or as pusher)
               start at least 3 ticks apart (Assumption 3: a push occupies its blocks for 3 game ticks).
  Periodicity (the flying-machine property, in its weakest form): after k periods T (for k <= K) the SUM of
  all block positions is translated by C * k * v.  Since `acts` is a finite list, true periodicity for all k
  is unsatisfiable for v <> 0; so theorems are stated over a FAMILY of traces F K, each periodic up to K periods.
  Conclusion: 13 * |v|_1 <= 4 * T, i.e. speed <= 4/13 blocks per game tick = 12/13 * 20/3 blocks per second.

  Proof idea (Myren): over k periods every block is pushed >= its displacement times, so the pushed
  block-ticks are >= 3 C k |v|; at least 1/12 as many actions exist, each occupying its pusher 3 ticks;
  all these occupations are disjoint per block, so they fit in C (kT + 2) block-ticks; let k -> infinity.
-/
import UM.Basic

namespace UM.Myren

/-- Integer vectors of Z^3. -/
structure V3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

def V3.add (a b : V3) : V3 := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩
def V3.sub (a b : V3) : V3 := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩
def V3.zero : V3 := ⟨0, 0, 0⟩
def V3.smul (k : Int) (a : V3) : V3 := ⟨k * a.x, k * a.y, k * a.z⟩
/-- l1 norm -/
def V3.norm1 (a : V3) : Nat := a.x.natAbs + a.y.natAbs + a.z.natAbs

def vsum : List V3 → V3
  | [] => V3.zero
  | a :: as => a.add (vsum as)

structure Act (C : Nat) where
  time : Nat
  pusher : Fin C
  pushed : List (Fin C)

/-- Block b takes part in action a. -/
def Act.involves {C} (a : Act C) (b : Fin C) : Bool := a.pusher == b || a.pushed.contains b

structure PushTrace where
  C : Nat
  pos : Fin C → Nat → V3
  acts : List (Act C)
  limit : ∀ a ∈ acts, a.pushed.length ≤ 12 ∧ a.pushed.Nodup ∧ a.pusher ∉ a.pushed
  move : ∀ (b : Fin C) (t : Nat),
    ((pos b (t + 1)).sub (pos b t)).norm1 ≤ (acts.filter (fun a => a.time == t && a.pushed.contains b)).length
  busy : ∀ (i j : Fin acts.length) (b : Fin C), i ≠ j →
    acts[i].involves b = true → acts[j].involves b = true →
    acts[i].time + 3 ≤ acts[j].time ∨ acts[j].time + 3 ≤ acts[i].time

/-- Sum of all block positions at tick t. -/
def PushTrace.total (P : PushTrace) (t : Nat) : V3 := vsum ((List.finRange P.C).map (fun b => P.pos b t))

/-- Periodic up to K periods, with period T and displacement v (in the sum-of-positions sense). -/
def PushTrace.PeriodicUpTo (P : PushTrace) (K T : Nat) (v : V3) : Prop :=
  ∀ k : Nat, k ≤ K → P.total (k * T) = (P.total 0).add (V3.smul (P.C * k) v)

/-- Myren's theorem over a family of traces, the K-th periodic up to K periods. -/
def MyrenBound : Prop :=
  ∀ (F : Nat → PushTrace) (T : Nat) (v : V3),
    (∀ K, 0 < (F K).C ∧ (F K).PeriodicUpTo K T v) → 13 * v.norm1 ≤ 4 * T

end UM.Myren
