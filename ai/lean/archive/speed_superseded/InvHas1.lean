import UM.Speed.InvHasP
namespace UM.Speed
open UM

def EngH (n : Nat) : Prop :=
    (∀ a0 a1 a2 a3 a4, Pres RH (setBlock n a0 a1 a2 a3 a4)) ∧
    (∀ a0 a1 a2 a3, Pres RH (chunkSet n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3, Pres RH (onPlace n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2, Pres RH (affectRemoval n a0 a1 a2)) ∧
    (∀ a0 a1 a2 a3, Pres RH (neighborChanged n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3 a4, Pres RH (updateOrDestroy n a0 a1 a2 a3 a4)) ∧
    (∀ a0 a1 a2, Pres RH (destroyBlock n a0 a1 a2)) ∧
    (∀ a0 a1, Pres RH (updateNeighborsAt n a0 a1)) ∧
    (∀ a0 a1 a2 a3, Pres RH (updateNeighbourShapes n a0 a1 a2 a3)) ∧
    (∀ a0, Pres RH (addAndRun n a0)) ∧
    (Pres RH (runUpdates n)) ∧
    (Pres RH (innerRun n)) ∧
    (∀ a0, Pres RH (runNext n a0)) ∧
    (∀ a0 a1, Pres RH (updateNeighborsInFront n a0 a1)) ∧
    (∀ a0 a1, Pres RH (checkIfExtend n a0 a1)) ∧
    (∀ a0 a1 a2 a3, Pres RH (triggerEvent n a0 a1 a2 a3)) ∧
    (∀ a0 a1 a2 a3, Pres RH (moveBlocks n a0 a1 a2 a3)) ∧
    (∀ a0, Pres RH (beFinalTick n a0)) ∧
    (∀ a0, Pres RH (beTick n a0)) ∧
    (∀ a0 a1, Pres RH (blockTick n a0 a1))

theorem rh_outOfFuel {α} [Inhabited α] : Pres RH (outOfFuel : M α) :=
  pres_bind rh_trans (rh_setOos _) (fun _ => pres_pure rh_refl _)

theorem engH_zero : EngH 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a0 a1 a2 a3 a4; rw [setBlock.eq_1]; exact rh_outOfFuel
  · intro a0 a1 a2 a3; rw [chunkSet.eq_1]; exact rh_outOfFuel
  · intro a0 a1 a2 a3; rw [onPlace.eq_1]; exact rh_outOfFuel
  · intro a0 a1 a2; rw [affectRemoval.eq_1]; exact rh_outOfFuel
  · intro a0 a1 a2 a3; rw [neighborChanged.eq_1]; exact rh_outOfFuel
  · intro a0 a1 a2 a3 a4; rw [updateOrDestroy.eq_1]; exact rh_outOfFuel
  · intro a0 a1 a2; rw [destroyBlock.eq_1]; exact rh_outOfFuel
  · intro a0 a1; rw [updateNeighborsAt.eq_1]; exact rh_outOfFuel
  · intro a0 a1 a2 a3; rw [updateNeighbourShapes.eq_1]; exact rh_outOfFuel
  · intro a0; rw [addAndRun.eq_1]; exact rh_outOfFuel
  · rw [runUpdates.eq_1]; exact rh_outOfFuel
  · rw [innerRun.eq_1]; exact rh_outOfFuel
  · intro a0; rw [runNext.eq_1]; exact rh_outOfFuel
  · intro a0 a1; rw [updateNeighborsInFront.eq_1]; exact rh_outOfFuel
  · intro a0 a1; rw [checkIfExtend.eq_1]; exact rh_outOfFuel
  · intro a0 a1 a2 a3; rw [triggerEvent.eq_1]; exact rh_outOfFuel
  · intro a0 a1 a2 a3; rw [moveBlocks.eq_1]; exact rh_outOfFuel
  · intro a0; rw [beFinalTick.eq_1]; exact rh_outOfFuel
  · intro a0; rw [beTick.eq_1]; exact rh_outOfFuel
  · intro a0 a1; rw [blockTick.eq_1]; exact rh_outOfFuel

theorem rh_playNote (st p) : Pres RH (playNote st p) := by
  unfold playNote
  repeat' (first | with_reducible exact rh_blockEvent _ | has_step)
theorem rh_updateShape (st p d np ns) : Pres RH (updateShape st p d np ns) := by
  unfold updateShape
  repeat' (first | with_reducible exact rh_scheduleTick _ _ _ | has_step)
theorem rh_updateFromNeighbourShapes (st p) : Pres RH (updateFromNeighbourShapes st p) :=
  pres_foldlM_list rh_refl rh_trans _ _ (fun _ _ =>
    pres_bind rh_trans (pres_bind rh_trans (pres_get rh_refl) (fun _ => pres_pure rh_refl _))
      (fun _ => rh_updateShape _ _ _ _ _))

set_option hygiene false in
macro "rh_step" : tactic => `(tactic| first
  | with_reducible exact rh_playNote _ _
  | with_reducible exact rh_updateFromNeighbourShapes _ _
  | with_reducible exact rh_updateShape _ _ _ _ _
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
  | with_reducible exact rh_scheduleTick _ _ _
  | with_reducible exact rh_blockEvent _
  | with_reducible exact rh_writeCell _ _ _ _
  | with_reducible exact rh_getBE _
  | with_reducible exact rh_removeBlockEntity _
  | with_reducible exact rh_updateTicker _
  | with_reducible refine rh_newSet _ _ _ _ _ _ _ (fun _ => ?_)
  | has_step)


end UM.Speed
