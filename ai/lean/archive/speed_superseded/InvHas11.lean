import UM.Speed.InvHas10
import UM.Speed.InvLow11
namespace UM.Speed
open UM

theorem rh_boundTick (n id : Nat) : Pres RH (boundTick n id) := by
  have hb : ∀ a0, Pres RH (beTick n a0) := fun a0 => (engH n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a0
  unfold boundTick
  repeat' (first | with_reducible exact hb _ | has_step)

theorem rh_tbody (n w kept) : Pres RH (tbody n w kept) := by
  unfold tbody
  repeat' (first | with_reducible exact rh_boundTick n _ | has_step)

theorem ph1_rh (n : Nat) : Pres RH (blockTicksPhase n) := by
  have hb : ∀ a0 a1, Pres RH (blockTick n a0 a1) := fun a0 a1 =>
    (engH n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 a0 a1
  unfold blockTicksPhase
  repeat' (first | with_reducible exact hb _ _ | has_step)

theorem ph2_rh (n : Nat) : Pres RH (runBlockEvents n) := by
  induction n with
  | zero => rw [runBlockEvents.eq_1]; exact rh_setOos _
  | succ k ih =>
    have hT : ∀ a0 a1 a2 a3, Pres RH (triggerEvent k a0 a1 a2 a3) := fun a0 a1 a2 a3 =>
      (engH k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a0 a1 a2 a3
    rw [runBlockEvents.eq_2]
    repeat' (first | with_reducible exact hT _ _ _ _ | with_reducible exact ih | has_step)

theorem ph3_rh (n : Nat) : Pres RH (tickBlockEntities n) := by
  rw [tbe_eq]
  have := fun (l : List Nat) => pres_forIn_list rh_refl rh_trans l ([] : List Nat) (f := tbody n) (fun w k => rh_tbody n w k)
  repeat' (first | with_reducible exact this _ | has_step)


def HasLvPhases : Prop :=
  (∀ n s, Ret.HasLv s → (ph1 n s).oos = none → Ret.HasLv (ph1 n s)) ∧
  (∀ n s, Ret.HasLv s → (ph2 n s).oos = none → Ret.HasLv (ph2 n s)) ∧
  (∀ n s, Ret.HasLv s → (ph3 n s).oos = none → Ret.HasLv (ph3 n s))

theorem hasLvPhases : HasLvPhases :=
  ⟨fun n s h _ => ph1_rh n s h, fun n s h _ => ph2_rh n s h, fun n s h _ => ph3_rh n s h⟩

theorem hasLvEvent : HasLvEvent := fun k st p b0 b1 s h _ =>
  (engH k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 st p b0 b1 s h

theorem lowEvent' : LowEvent' := fun k st p b0 b1 s h ho =>
  ⟨lowEvent k st p b0 b1 s h.1 ho, hasLvEvent k st p b0 b1 s h.2 ho⟩

end UM.Speed
#print axioms UM.Speed.hasLvPhases
#print axioms UM.Speed.lowEvent'
