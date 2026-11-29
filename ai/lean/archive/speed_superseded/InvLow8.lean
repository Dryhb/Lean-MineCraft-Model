import UM.Speed.InvLow1
namespace UM.Speed
open UM UM.Speed.X

theorem rl_match_low {α} (x : BS) (A : Bool → Dir → M α) (B : M α)
    (hA : ∀ s f, Pres RL (A s f)) (hB : Pres RL B) :
    Pres RL (match x with | .moving s f => A s f | _ => B) := by
  cases x <;> first | exact hA _ _ | exact hB

theorem engL_succ_18 (n : Nat) (ih : EngL n) : (∀ a0, Pres RL (beTick (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro id
  rw [beTick.eq_2]
  intro s hs
  refine bindP LowOK LowOK LowOK (x := (get : M St)) (fun s h => h) (fun s0 s' h1 => ?_) s hs
  refine bindP LowOK (LowEx id) LowOK (fun s h => lowEx_beSet id _ s h) (fun _ s2 h2 => ?_) s' h1
  rw [bind_beOf]
  by_cases hc : s2.bes[id]!.progressO ≥ 2
  · rw [if_pos hc]
    refine bindP (LowEx id) (LowEx id) LowOK (fun s h => rx_removeBlockEntity id _ s h) (fun _ s3 h3 => ?_) s2 h2
    refine bindP (LowEx id) LowOK LowOK (fun s h => lowOK_set_removed id s h) (fun _ s4 h4 => ?_) s3 h3
    refine (fun (g : Pres RL _) => g s4 h4) ?_
    refine pres_bind rl_trans (rl_getS _) (fun x => ?_)
    refine rl_match_low x _ _ (fun _ _ => ?_) (pres_pure rl_refl _)
    refine pres_bind rl_trans (rl_updateFromNeighbourShapes _ _) (fun ns => ?_)
    refine pres_ite ?_ ?_
    · exact pres_bind rl_trans (pres_discard (h0 _ _ _ _ _)) (fun _ => h5 _ _ _ _ _)
    · exact pres_bind rl_trans (pres_discard (h0 _ _ _ _ _)) (fun _ => h9 _)
  · rw [if_neg hc]
    exact rl_beSet id (fun b => { b with progress := min (b.progress + 1) 2 }) (fun _ => Or.inr ⟨rfl, rfl⟩) s2 (lowOK_of_ex id s2 h2 hc)

end UM.Speed
