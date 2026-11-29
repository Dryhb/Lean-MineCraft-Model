import UM.Speed.InvPresMv2
namespace UM.Speed
open UM UM.Speed.X

theorem rm_match_mv' {α} (x : BS) (A : Bool → Dir → M α) (B : M α)
    (hA : ∀ s f, Pres RM (A s f)) (hB : Pres RM B) :
    Pres RM (match x with | .moving s f => A s f | _ => B) := by
  cases x <;> first | exact hA _ _ | exact hB

theorem engM_succ_17 (n : Nat) (ih : EngM n) : (∀ a0, Pres RM (beFinalTick (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro id
  rw [beFinalTick.eq_2]
  refine pres_bind rm_trans (rm_beOf _) (fun be => ?_)
  refine pres_ite ?_ (pres_pure rm_refl _)
  refine pres_bind rm_trans (rm_beSet _ _ (fun _ => rfl)) (fun _ => ?_)
  refine pres_bind rm_trans (rm_removeBlockEntity _) (fun _ => ?_)
  refine pres_bind rm_trans (rm_beSet _ _ (fun _ => rfl)) (fun _ => ?_)
  refine pres_bind rm_trans (rm_getS _) (fun x => ?_)
  refine rm_match_mv' x _ _ (fun _ _ => ?_) (pres_pure rm_refl _)
  show Pres RM (if be.source = true then _ else _)
  refine pres_ite ?_ ?_
  · exact pres_bind rm_trans (pres_pure rm_refl _) (fun _ => pres_bind rm_trans (pres_discard (h0 _ _ _ _ _)) (fun _ => h9 _))
  · exact pres_bind rm_trans (rm_updateFromNeighbourShapes _ _) (fun _ => pres_bind rm_trans (pres_discard (h0 _ _ _ _ _)) (fun _ => h9 _))

end UM.Speed
