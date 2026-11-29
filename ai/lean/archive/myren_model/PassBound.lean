/-
  UM.PassBound : the +x-only bound 6.1017 b/s (research/idea3b/REPORT.md), Myren framing.
  Class: every block move is +x and every piston faces +x (L' = 3).

  LAYER A (arithmetic, target `PassBoundA`): a piston trace with the PASS hypothesis
      P_N + 9 * Snp_N <= 3 * M * N + κ        (M = non-piston count, Snp_N = non-piston pushed participations)
  i.e. "acts <= 3 * (non-piston slack ticks)" + boundary constant, gives 59 |v| <= 18 T (= 18/59 blocks/tick ≈ 6.1017 b/s).
  Proof: pistons 9P + 9Sp <= 3n(N+2) (density lemma x3) + pass  =>  10P + 9S <= 3cN + O(1); S <= 12P  =>
         118 S <= 36 c N + O(1); S >= c k |v| (N = kT); limit k -> infinity.
  LAYER B (target `PassLemma`): the pass hypothesis follows from geometric/power axioms of a +x trace
  (F1 extended piston immobile from extension to retraction+2; F2 retraction needs a power loss caused by a
  non-piston at an offset in N0 moving at that tick; F3 non-piston moves >= 3 ticks apart), via the per-offset
  bound "acts cut by X at offset b <= slack_X / 3 + O(1)" (certified potential, research/idea3b/pass_cert.c).
  LAYER C (later): engine bridge.
-/
import UM.MyrenDensity

namespace UM.Myren

/-- non-piston pushed participations of the actions with time < N -/
def PistonTrace.snp (Q : PistonTrace) (N : Nat) : Nat :=
  ((Q.acts.filter (fun a => decide (a.time < N))).map
    (fun a => (a.pushed.filter (fun b => !Q.isPiston b)).length)).sum

def PistonTrace.nActs (Q : PistonTrace) (N : Nat) : Nat := (Q.acts.filter (fun a => decide (a.time < N))).length

structure PassTrace extends PistonTrace where
  κ : Nat
  pass : ∀ N, toPistonTrace.nActs N + 9 * toPistonTrace.snp N ≤ 3 * (C - toPistonTrace.nP) * N + κ

/-- LAYER A target. -/
def PassBoundA : Prop :=
  ∀ (F : Nat → PassTrace) (T : Nat) (v : V3) (c n κ : Nat), 0 < c →
    (∀ K, (F K).C = c ∧ (F K).nP = n ∧ (F K).κ = κ ∧ (F K).toPushTrace.PeriodicUpTo K T v) →
    59 * v.norm1 ≤ 18 * T

end UM.Myren
