import UM.Speed.InvPresMv2D
namespace UM.Speed
open UM

theorem rm_boundTick (n id : Nat) : Pres RM (boundTick n id) := by
  have hb : ∀ a0, Pres RM (beTick n a0) := fun a0 => (engM n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a0
  unfold boundTick
  repeat' (first | with_reducible exact hb _ | mv_step)

theorem rm_tbody (n w kept) : Pres RM (tbody n w kept) := by
  unfold tbody
  repeat' (first | with_reducible exact rm_boundTick n _ | mv_step)

theorem ph1_rm (n : Nat) : Pres RM (blockTicksPhase n) := by
  have hb : ∀ a0 a1, Pres RM (blockTick n a0 a1) := fun a0 a1 =>
    (engM n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 a0 a1
  unfold blockTicksPhase
  repeat' (first | with_reducible exact hb _ _ | mv_step)

theorem ph2_rm (n : Nat) : Pres RM (runBlockEvents n) := by
  induction n with
  | zero => rw [runBlockEvents.eq_1]; exact rm_setOos _
  | succ k ih =>
    have hT : ∀ a0 a1 a2 a3, Pres RM (triggerEvent k a0 a1 a2 a3) := fun a0 a1 a2 a3 =>
      (engM k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a0 a1 a2 a3
    rw [runBlockEvents.eq_2]
    repeat' (first | with_reducible exact hT _ _ _ _ | with_reducible exact ih | mv_step)

theorem ph3_rm (n : Nat) : Pres RM (tickBlockEntities n) := by
  rw [tbe_eq]
  have := fun (l : List Nat) => pres_forIn_list rm_refl rm_trans l ([] : List Nat) (f := tbody n) (fun w k => rm_tbody n w k)
  repeat' (first | with_reducible exact this _ | mv_step)


theorem mvPhases : MvPhases :=
  ⟨fun n s h => ph1_rm n s h, fun n s h _ => ph2_rm n s h, fun n s h => ph3_rm n s h⟩

theorem mvEvent : MvEvent := fun k st p b0 b1 s h _ =>
  (engM k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 st p b0 b1 s h

end UM.Speed
#print axioms UM.Speed.mvPhases
#print axioms UM.Speed.mvEvent
