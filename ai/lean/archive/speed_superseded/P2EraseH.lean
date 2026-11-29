import UM.Speed.P2EraseG
import UM.Speed.P2Shadow

namespace UM.Speed.X
open UM UM.Speed

theorem mbRest_om (n p dir sticky ext) : Pres OR (mbRest n p dir sticky ext) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := engOR n
  unfold mbRest
  repeat' pres_step ORprim


theorem QB.live {a b : St} (h : QB a b) (hL : LiveMv a) : LiveMv b := by
  intro p hp
  rw [h.qs.2.1 p] at hp
  have h1 := hL p hp
  have h2 := hasBE_cr (h.2.1 p)
  rw [hasBE_moving, hasBE_moving, h1] at h2
  exact h2.symm

theorem QB.beOK {a b : St} (h : QB a b) (hok : BeOK a) : BeOK b := by
  refine ⟨fun p id hid => ?_, fun p id hid hr => ?_⟩
  · rcases h.2.2 p with e | ⟨e, _⟩
    · rw [e] at hid; rw [h.1]; exact hok.1 p id hid
    · rw [e] at hid; cases hid
  · rcases h.2.2 p with e | ⟨e, _⟩
    · rw [e] at hid; rw [h.1] at hr ⊢; exact hok.2 p id hid hr
    · rw [e] at hid; cases hid

def mbPre (n : Nat) (p : Pos) (dir : Dir) (ext : Bool) (t : St) : St :=
  if ext then t else
    match t.world (p.rel dir) with
    | .head .. => ((setBlock n .armToAir (p.rel dir) .air 276 512).run t).2
    | _ => t

theorem mbPre_ok (n : Nat) (p : Pos) (dir : Dir) (ext : Bool) (t : St) :
    Ok t (mbPre n p dir ext t) ∧ (ext = true → mbPre n p dir ext t = t) := by
  unfold mbPre
  cases ext
  · refine ⟨?_, fun h => absurd h (by simp)⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hh : t.world (p.rel dir) with
    | head a b c =>
      simp only []
      have hb : (t.world (p.rel dir)).hasBE = false := by rw [hh]; rfl
      rcases setBlock_specX n .armToAir (p.rel dir) .air 276 512 t hb (fun h => by simp [BS.hasBE] at h) with h | h
      · exact Or.inl h
      · refine Or.inr ((?_ : QB t (wr t (p.rel dir) .air)).trans (QB.of_Qx h))
        refine ⟨rfl, fun q => ?_, fun q => Or.inl rfl⟩
        show CR (t.world q) (updFun t.world (p.rel dir) .air q)
        by_cases hq : q = p.rel dir
        · subst hq
          simp only [updFun, ↓reduceIte]
          rw [hh]
          exact Or.inr (Or.inr ⟨Or.inr (Or.inl ⟨a, b, c, rfl⟩), rfl⟩)
        · simp only [updFun, hq, ↓reduceIte]; exact CR_refl _
    | _ => exact Or.inr (QB.refl t)
  · exact ⟨Or.inr (QB.refl t), fun _ => rfl⟩

end UM.Speed.X
