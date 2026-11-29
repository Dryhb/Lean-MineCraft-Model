import UM.Speed.InvLowP
namespace UM.Speed
open UM

def EngL (n : Nat) : Prop :=
    (∀ a0 a1 a2 a3 a4, Pres RL (setBlock n a0 a1 a2 a3 a4)) ∧
    (∀ a0 a1 a2 a3, Pres RL (chunkSet n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3, Pres RL (onPlace n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2, Pres RL (affectRemoval n a0 a1 a2)) ∧
    (∀ a0 a1 a2 a3, Pres RL (neighborChanged n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3 a4, Pres RL (updateOrDestroy n a0 a1 a2 a3 a4)) ∧
    (∀ a0 a1 a2, Pres RL (destroyBlock n a0 a1 a2)) ∧
    (∀ a0 a1, Pres RL (updateNeighborsAt n a0 a1)) ∧
    (∀ a0 a1 a2 a3, Pres RL (updateNeighbourShapes n a0 a1 a2 a3)) ∧
    (∀ a0, Pres RL (addAndRun n a0)) ∧
    (Pres RL (runUpdates n)) ∧
    (Pres RL (innerRun n)) ∧
    (∀ a0, Pres RL (runNext n a0)) ∧
    (∀ a0 a1, Pres RL (updateNeighborsInFront n a0 a1)) ∧
    (∀ a0 a1, Pres RL (checkIfExtend n a0 a1)) ∧
    (∀ a0 a1 a2 a3, Pres RL (triggerEvent n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3, Pres RL (moveBlocks n a0 a1 a2 a3)) ∧
    (∀ a0, Pres RL (beFinalTick n a0)) ∧
    (∀ a0, Pres RL (beTick n a0)) ∧
    (∀ a0 a1, Pres RL (blockTick n a0 a1))

theorem rl_outOfFuel {α} [Inhabited α] : Pres RL (outOfFuel : M α) :=
  pres_bind rl_trans (rl_setOos _) (fun _ => pres_pure rl_refl _)

theorem engL_zero : EngL 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a0 a1 a2 a3 a4; rw [setBlock.eq_1]; exact rl_outOfFuel
  · intro a0 a1 a2 a3; rw [chunkSet.eq_1]; exact rl_outOfFuel
  · intro a0 a1 a2 a3; rw [onPlace.eq_1]; exact rl_outOfFuel
  · intro a0 a1 a2; rw [affectRemoval.eq_1]; exact rl_outOfFuel
  · intro a0 a1 a2 a3; rw [neighborChanged.eq_1]; exact rl_outOfFuel
  · intro a0 a1 a2 a3 a4; rw [updateOrDestroy.eq_1]; exact rl_outOfFuel
  · intro a0 a1 a2; rw [destroyBlock.eq_1]; exact rl_outOfFuel
  · intro a0 a1; rw [updateNeighborsAt.eq_1]; exact rl_outOfFuel
  · intro a0 a1 a2 a3; rw [updateNeighbourShapes.eq_1]; exact rl_outOfFuel
  · intro a0; rw [addAndRun.eq_1]; exact rl_outOfFuel
  · rw [runUpdates.eq_1]; exact rl_outOfFuel
  · rw [innerRun.eq_1]; exact rl_outOfFuel
  · intro a0; rw [runNext.eq_1]; exact rl_outOfFuel
  · intro a0 a1; rw [updateNeighborsInFront.eq_1]; exact rl_outOfFuel
  · intro a0 a1; rw [checkIfExtend.eq_1]; exact rl_outOfFuel
  · intro a0 a1 a2 a3; rw [triggerEvent.eq_1]; exact rl_outOfFuel
  · intro a0 a1 a2 a3; rw [moveBlocks.eq_1]; exact rl_outOfFuel
  · intro a0; rw [beFinalTick.eq_1]; exact rl_outOfFuel
  · intro a0; rw [beTick.eq_1]; exact rl_outOfFuel
  · intro a0 a1; rw [blockTick.eq_1]; exact rl_outOfFuel

theorem rl_playNote (st p) : Pres RL (playNote st p) := by
  unfold playNote
  repeat' (first | with_reducible exact rl_blockEvent _ | low_step)
theorem rl_updateShape (st p d np ns) : Pres RL (updateShape st p d np ns) := by
  unfold updateShape
  repeat' (first | with_reducible exact rl_scheduleTick _ _ _ | low_step)
theorem rl_updateFromNeighbourShapes (st p) : Pres RL (updateFromNeighbourShapes st p) :=
  pres_foldlM_list rl_refl rl_trans _ _ (fun _ _ =>
    pres_bind rl_trans (pres_bind rl_trans (pres_get rl_refl) (fun _ => pres_pure rl_refl _))
      (fun _ => rl_updateShape _ _ _ _ _))

set_option hygiene false in
macro "rl_step" : tactic => `(tactic| first
  | with_reducible exact rl_playNote _ _
  | with_reducible exact rl_updateFromNeighbourShapes _ _
  | with_reducible exact rl_updateShape _ _ _ _ _
  | with_reducible exact h0 _ _ _ _ _
  | with_reducible exact h1 _ _ _ _
  | with_reducible exact h2 _ _ _ _
  | with_reducible exact h3 _ _ _
  | with_reducible exact h4 _ _ _ _
  | with_reducible exact h5 _ _ _ _ _
  | with_reducible exact h6 _ _ _
  | with_reducible exact h7 _ _
  | with_reducible exact h8 _ _ _ _
  | with_reducible exact h9 _
  | with_reducible exact h10
  | with_reducible exact h11
  | with_reducible exact h12 _
  | with_reducible exact h13 _ _
  | with_reducible exact h14 _ _
  | with_reducible exact h15 _ _ _ _
  | with_reducible exact h16 _ _ _ _
  | with_reducible exact h17 _
  | with_reducible exact h18 _
  | with_reducible exact h19 _ _
  | with_reducible exact rl_scheduleTick _ _ _
  | with_reducible exact rl_blockEvent _
  | with_reducible exact rl_writeCell _ _ _ _
  | with_reducible exact rl_getBE _
  | with_reducible exact rl_removeBlockEntity _
  | with_reducible exact rl_updateTicker _
  | with_reducible refine rl_newSet _ _ _ _ _ _ _ (fun _ => ?_)
  | low_step)


end UM.Speed
