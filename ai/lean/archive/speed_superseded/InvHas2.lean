import UM.Speed.InvHas1
namespace UM.Speed
open UM UM.Speed.X

theorem get_run_eq_has {α} (f : St → M α) (s : St) : (get >>= f).run s = (f s).run s := rfl

set_option hygiene false in
macro "rh_step3" : tactic => `(tactic| first
  | with_reducible refine pres_forIn_mem rh_refl rh_trans _ _ (fun _ _ _ => ?_)
  | rh_step)

set_option maxHeartbeats 8000000 in
theorem mbRest_has (n : Nat) (ih : EngH n) (p : Pos) (dir : Dir) (sticky ext : Bool) :
    Pres RH (mbRest n p dir sticky ext) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro s
  unfold mbRest
  rw [get_run_eq_has]
  rcases h : resolve s p dir ext with _ | ⟨_ | _, r⟩
  · simp only [h]
    exact (fun (g : Pres RH _) => g s) (by repeat' rh_step) 
  · simp only [h]
    exact (fun (g : Pres RH _) => g s) (by repeat' rh_step) 
  · simp only [h]
    rw [get_run_eq_has]
    have hres := resolve_nm s p dir ext r h
    refine (fun (g : Pres RH _) => g s) ?_
    repeat' rh_step3

end UM.Speed
