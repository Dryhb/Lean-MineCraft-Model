import UM.Speed.InvHas1
namespace UM.Speed
open UM UM.Speed.X

theorem rh_match_has' {α} (x : BS) (A : Bool → Dir → M α) (B : M α)
    (hA : ∀ s f, Pres RH (A s f)) (hB : Pres RH B) :
    Pres RH (match x with | .moving s f => A s f | _ => B) := by
  cases x <;> first | exact hA _ _ | exact hB

theorem engH_succ_17 (n : Nat) (ih : EngH n) : (∀ a0, Pres RH (beFinalTick (n+1) a0)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro id
  rw [beFinalTick.eq_2]
  refine pres_bind rh_trans (rh_beOf _) (fun be => ?_)
  refine pres_ite ?_ (pres_pure rh_refl _)
  refine pres_bind rh_trans (rh_beSet _ _ (fun _ => by first | exact Or.inl rfl | exact Or.inr ⟨rfl, rfl⟩)) (fun _ => ?_)
  refine pres_bind rh_trans (rh_removeBlockEntity _) (fun _ => ?_)
  refine pres_bind rh_trans (rh_beSet _ _ (fun _ => by first | exact Or.inl rfl | exact Or.inr ⟨rfl, rfl⟩)) (fun _ => ?_)
  refine pres_bind rh_trans (rh_getS _) (fun x => ?_)
  refine rh_match_has' x _ _ (fun _ _ => ?_) (pres_pure rh_refl _)
  show Pres RH (if be.source = true then _ else _)
  refine pres_ite ?_ ?_
  · exact pres_bind rh_trans (pres_pure rh_refl _) (fun _ => pres_bind rh_trans (pres_discard (h0 _ _ _ _ _)) (fun _ => h9 _))
  · exact pres_bind rh_trans (rh_updateFromNeighbourShapes _ _) (fun _ => pres_bind rh_trans (pres_discard (h0 _ _ _ _ _)) (fun _ => h9 _))

end UM.Speed
