import UM.Speed.InvPresMv2
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engM_succ_15 (n : Nat) (ih : EngM n) : (∀ a0 a1 a2 a3, Pres RM (triggerEvent (n+1) a0 a1 a2 a3)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3
  rw [triggerEvent.eq_def]
  dsimp (config := {zeta := false}) only
  repeat' rm_step

end UM.Speed
