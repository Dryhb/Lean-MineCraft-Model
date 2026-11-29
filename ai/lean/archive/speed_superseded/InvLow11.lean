import UM.Speed.InvLow10
namespace UM.Speed
open UM

theorem rl_boundTick (n id : Nat) : Pres RL (boundTick n id) := by
  have hb : ∀ a0, Pres RL (beTick n a0) := fun a0 => (engL n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a0
  unfold boundTick
  repeat' (first | with_reducible exact hb _ | low_step)

theorem rl_tbody (n w kept) : Pres RL (tbody n w kept) := by
  unfold tbody
  repeat' (first | with_reducible exact rl_boundTick n _ | low_step)

theorem ph1_rl (n : Nat) : Pres RL (blockTicksPhase n) := by
  have hb : ∀ a0 a1, Pres RL (blockTick n a0 a1) := fun a0 a1 =>
    (engL n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 a0 a1
  unfold blockTicksPhase
  repeat' (first | with_reducible exact hb _ _ | low_step)

theorem ph2_rl (n : Nat) : Pres RL (runBlockEvents n) := by
  induction n with
  | zero => rw [runBlockEvents.eq_1]; exact rl_setOos _
  | succ k ih =>
    have hT : ∀ a0 a1 a2 a3, Pres RL (triggerEvent k a0 a1 a2 a3) := fun a0 a1 a2 a3 =>
      (engL k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a0 a1 a2 a3
    rw [runBlockEvents.eq_2]
    repeat' (first | with_reducible exact hT _ _ _ _ | with_reducible exact ih | low_step)

theorem ph3_rl (n : Nat) : Pres RL (tickBlockEntities n) := by
  rw [tbe_eq]
  have := fun (l : List Nat) => pres_forIn_list rl_refl rl_trans l ([] : List Nat) (f := tbody n) (fun w k => rl_tbody n w k)
  repeat' (first | with_reducible exact this _ | low_step)


theorem lowPhases : LowPhases :=
  ⟨fun n s h _ => ph1_rl n s h, fun n s h _ => ph2_rl n s h, fun n s h _ => ph3_rl n s h⟩

theorem lowEvent : LowEvent := fun k st p b0 b1 s h _ =>
  (engL k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 st p b0 b1 s h

end UM.Speed
#print axioms UM.Speed.lowPhases
#print axioms UM.Speed.lowEvent
