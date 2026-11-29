/-
  UM.Speed.Final : Myren's speed cap on the full engine model.
  Valid = `Inv''` (the inductive invariant: Inv' (BE / ticker bookkeeping J, idle updater, no pending
  tickers, not ticking) + movedOK) and not handling a tick.  Every plain world (`St.ofList`) is valid.
-/
import UM.Speed.Reduce
import UM.Speed.P2Final
import UM.Speed.P1
import UM.Speed.P3
import UM.Speed.Frame
import UM.Speed.InvMove

namespace UM.Speed
open UM

theorem inv''_same {s s' : St} (h : Inv'' s) (hJ : SameJ s s') (hu : s'.upStack = s.upStack)
    (ha : s'.upAdded = s.upAdded) (hc : s'.upCount = s.upCount) (ht : s'.tickingBE = s.tickingBE)
    (hp : s'.pendingT = s.pendingT) : Inv'' s' :=
  ⟨⟨J_of_same hJ h.base.J, by unfold idle; rw [hu, ha, hc]; exact h.base.idle, by rw [ht]; exact h.base.ticking,
    by rw [hp]; exact h.base.pend⟩, fun id hid => by rw [hJ.2.1] at hid ⊢; exact h.moved id hid⟩

theorem evFactI'' : EvFactI Inv'' := fun k st p b0 b1 s hst hi hh ho hr hz =>
  evFact_of extFact retFact k st p b0 b1 s hst hi.toInv hh ho hr hz

theorem p2SpecI'' (hE : MvEvent) : P2SpecI Inv'' :=
  p2Spec_ofI Inv'' (fun s rest h => (inv''_same h ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl)) evFactI''
    (fun k st p b0 b1 s _ hi _ _ ho => trigger_inv''_of hE k st p b0 b1 s hi ho)

/-- 80/13 b/s, modulo the movedOK preservation (`MvPhases`, `MvEvent`). -/
theorem speed_bound_of (hM : MvPhases) (hE : MvEvent) : SpeedBoundI Inv'' :=
  reduceI Inv'' (fun _ h => h.toInv) (fun _ h => (inv''_same h ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl)) (fun _ h => (inv''_same h ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl)) frameSpec (invSpecJM_of hM) handSpec
    p1Spec (p2SpecI'' hE) p3Spec

/-- MAIN THEOREM (Myren, push limit 12, no 0-tick): every valid non-empty flying machine with period T
    and displacement v satisfies 13·|v|₁ ≤ 4·T, i.e. speed ≤ 4/13 blocks/gt = 80/13 b/s. -/
theorem speed_bound : SpeedBoundI Inv'' := speed_bound_of mvPhases mvEvent

end UM.Speed
#print axioms UM.Speed.speed_bound
