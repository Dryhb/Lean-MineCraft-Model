import UM.Speed.InvPresMv2B
namespace UM.Speed
open UM UM.Speed.X

set_option maxHeartbeats 8000000 in
theorem engM_succ_16 (n : Nat) (ih : EngM n) : (∀ a0 a1 a2 a3, Pres RM (moveBlocks (n+1) a0 a1 a2 a3)) := by
  have ih0 := ih
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro a0 a1 a2 a3 t
  rw [mb_run]
  refine rm_trans _ _ _ ?_ (mbRest_mv n ih0 a0 a1 a2 a3 _)
  cases a3
  · show RM t (match t.world (a0.rel a1) with | .head .. => ((setBlock n .armToAir (a0.rel a1) .air 276 512).run t).2 | _ => t)
    cases hh : t.world (a0.rel a1) <;> simp only [hh]
    all_goals first | exact rm_refl t | exact h0 _ _ _ _ _ t
  · exact rm_refl t

end UM.Speed
