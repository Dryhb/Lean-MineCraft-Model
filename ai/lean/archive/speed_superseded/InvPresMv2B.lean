import UM.Speed.InvPresMv2
namespace UM.Speed
open UM UM.Speed.X

theorem get_run_eq {α} (f : St → M α) (s : St) : (get >>= f).run s = (f s).run s := rfl

set_option hygiene false in
macro "rm_step3" : tactic => `(tactic| first
  | with_reducible refine pres_forIn_mem rm_refl rm_trans _ _ (fun _ _ _ => ?_)
  | exact rm_newBE _ _ _ _ _ _ (shape_nm hres ‹_›)
  | rm_step)

set_option maxHeartbeats 8000000 in
theorem mbRest_mv (n : Nat) (ih : EngM n) (p : Pos) (dir : Dir) (sticky ext : Bool) :
    Pres RM (mbRest n p dir sticky ext) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := ih
  intro s
  unfold mbRest
  rw [get_run_eq]
  rcases h : resolve s p dir ext with _ | ⟨_ | _, r⟩
  · simp only [h]
    exact (fun (g : Pres RM _) => g s) (by repeat' rm_step) 
  · simp only [h]
    exact (fun (g : Pres RM _) => g s) (by repeat' rm_step) 
  · simp only [h]
    rw [get_run_eq]
    have hres := resolve_nm s p dir ext r h
    refine (fun (g : Pres RM _) => g s) ?_
    repeat' rm_step3

end UM.Speed
