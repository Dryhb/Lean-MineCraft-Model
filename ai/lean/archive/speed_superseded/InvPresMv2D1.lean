import UM.Speed.InvPresMv2
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engM_succ_10 (n : Nat) (ih : EngM n) : (Pres RM (runUpdates (n+1))) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  rw [runUpdates.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rm_step

set_option maxHeartbeats 8000000 in
theorem engM_succ_11 (n : Nat) (ih : EngM n) : (Pres RM (innerRun (n+1))) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  rw [innerRun.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rm_step

set_option maxHeartbeats 8000000 in
theorem engM_succ_12 (n : Nat) (ih : EngM n) : (∀ a0, Pres RM (runNext (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0
  rw [runNext.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rm_step

set_option maxHeartbeats 8000000 in
theorem engM_succ_13 (n : Nat) (ih : EngM n) : (∀ a0 a1, Pres RM (updateNeighborsInFront (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [updateNeighborsInFront.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rm_step

set_option maxHeartbeats 8000000 in
theorem engM_succ_14 (n : Nat) (ih : EngM n) : (∀ a0 a1, Pres RM (checkIfExtend (n+1) a0 a1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1
  rw [checkIfExtend.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rm_step

end UM.Speed
