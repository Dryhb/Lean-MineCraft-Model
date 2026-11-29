/-
  UM.Speed.InvLow : the extra invariant needed by the class-restricted block-event accounting
  (counterexample by agent K2: a live moving BE with progressO = 2 is never "finished" by beFinalTick, so a
  removeBlock deletes its block silently, lowering a piston weight without a 0-tick log).
  In every reachable state a live BE has progressO ≤ 1 (beTick lands it as soon as progressO reaches 2;
  beFinalTick sets 2 and removes it at once; newBE starts at 0).
-/
import UM.Speed.DefsK
import UM.Speed.Power

namespace UM.Speed
open UM

def LowOK (s : St) : Prop := ∀ id, id < s.bes.size → s.bes[id]!.removed = false → s.bes[id]!.progressO ≤ 1

/-- [L1] LowOK survives the three phases / one event (to prove like mvPhases/mvEvent in InvPresMv2*). -/
def LowPhases : Prop :=
  (∀ n s, LowOK s → (ph1 n s).oos = none → LowOK (ph1 n s)) ∧
  (∀ n s, LowOK s → (ph2 n s).oos = none → LowOK (ph2 n s)) ∧
  (∀ n s, LowOK s → (ph3 n s).oos = none → LowOK (ph3 n s))
def LowEvent : Prop := ∀ k st p b0 b1 (s : St), LowOK s → ((triggerEvent k st p b0 b1).run s).2.oos = none →
  LowOK ((triggerEvent k st p b0 b1).run s).2

end UM.Speed
