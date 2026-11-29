import UM.Speed.InvLow1
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engL_succ_0 (n : Nat) (ih : EngL n) : (∀ a0 a1 a2 a3 a4, Pres RL (setBlock (n+1) a0 a1 a2 a3 a4)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 a4
  rw [setBlock.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rl_step

set_option maxHeartbeats 8000000 in
theorem engL_succ_1 (n : Nat) (ih : EngL n) : (∀ a0 a1 a2 a3, Pres RL (chunkSet (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [chunkSet.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rl_step

set_option maxHeartbeats 8000000 in
theorem engL_succ_2 (n : Nat) (ih : EngL n) : (∀ a0 a1 a2 a3, Pres RL (onPlace (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [onPlace.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rl_step

set_option maxHeartbeats 8000000 in
theorem engL_succ_3 (n : Nat) (ih : EngL n) : (∀ a0 a1 a2, Pres RL (affectRemoval (n+1) a0 a1 a2)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2
  rw [affectRemoval.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rl_step

set_option maxHeartbeats 8000000 in
theorem engL_succ_4 (n : Nat) (ih : EngL n) : (∀ a0 a1 a2 a3, Pres RL (neighborChanged (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [neighborChanged.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rl_step

set_option maxHeartbeats 8000000 in
theorem engL_succ_5 (n : Nat) (ih : EngL n) : (∀ a0 a1 a2 a3 a4, Pres RL (updateOrDestroy (n+1) a0 a1 a2 a3 a4)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 a4
  rw [updateOrDestroy.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rl_step

set_option maxHeartbeats 8000000 in
theorem engL_succ_6 (n : Nat) (ih : EngL n) : (∀ a0 a1 a2, Pres RL (destroyBlock (n+1) a0 a1 a2)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2
  rw [destroyBlock.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rl_step

set_option maxHeartbeats 8000000 in
theorem engL_succ_7 (n : Nat) (ih : EngL n) : (∀ a0 a1, Pres RL (updateNeighborsAt (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [updateNeighborsAt.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rl_step

set_option maxHeartbeats 8000000 in
theorem engL_succ_8 (n : Nat) (ih : EngL n) : (∀ a0 a1 a2 a3, Pres RL (updateNeighbourShapes (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [updateNeighbourShapes.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rl_step

set_option maxHeartbeats 8000000 in
theorem engL_succ_9 (n : Nat) (ih : EngL n) : (∀ a0, Pres RL (addAndRun (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0
  rw [addAndRun.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rl_step

end UM.Speed
