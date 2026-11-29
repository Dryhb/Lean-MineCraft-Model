/-
  UM.MyrenDensity : refinement of Myren's bound by the density of pistons (myren_proof.txt, "goals"):
  only pistons can push, and pistons must travel too. With n pistons among C blocks (d = n/C)
  (stated over a family of traces F K with constant C = c, nP = n, periodic up to K periods):
      |v|_1 * (C + 12 n) <= 4 n T,   i.e. speed <= 4d/(12d+1) blocks/tick = 80d/(12d+1) b/s.
  For d = 1 this is Myren's 4/13 (80/13 b/s); it is strictly stronger whenever some block is not a piston.
  Proof idea: piston block-ticks: 3 (P + S_pistons) <= n (N+2); S_pistons >= n k |v| (pistons alone are
  periodic); P >= S/12 >= C k |v| / 12; divide by k -> infinity.
-/
import UM.Myren

namespace UM.Myren

/-- A push trace where only pistons push, and the pistons alone are periodic. -/
structure PistonTrace extends PushTrace where
  isPiston : Fin C → Bool
  pusherPiston : ∀ a ∈ acts, isPiston a.pusher = true

def PistonTrace.nP (Q : PistonTrace) : Nat := ((List.finRange Q.C).filter Q.isPiston).length

def PistonTrace.ptotal (Q : PistonTrace) (t : Nat) : V3 :=
  vsum (((List.finRange Q.C).filter Q.isPiston).map (fun b => Q.pos b t))

def PistonTrace.PeriodicPUpTo (Q : PistonTrace) (K T : Nat) (v : V3) : Prop :=
  ∀ k : Nat, k ≤ K → Q.ptotal (k * T) = (Q.ptotal 0).add (V3.smul (Q.nP * k) v)

/-- Density bound (to be proved). -/
def DensityBound : Prop :=
  ∀ (F : Nat → PistonTrace) (T : Nat) (v : V3) (c n : Nat), 0 < c →
    (∀ K, (F K).C = c ∧ (F K).nP = n ∧ (F K).toPushTrace.PeriodicUpTo K T v ∧ (F K).PeriodicPUpTo K T v) →
    v.norm1 * (c + 12 * n) ≤ 4 * n * T

end UM.Myren
