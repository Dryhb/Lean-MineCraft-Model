import UM.Speed.P3
import UM.Speed.DensK1
namespace UM.Speed.X
open UM UM.Speed

theorem Ph.blk {a b : St} (h : Ph a b) {p : Pos} (hr : b.view.real p = true) :
    (a.view.blk p).btype = (b.view.blk p).btype := by
  by_cases hm : (b.world p).isMoving = true
  · have ha : (a.world p).isMoving = true := by rw [h.c1 p hm]; exact hm
    rw [real_m b p hm] at hr
    rw [blk_m a p ha, blk_m b p hm]
    cases hb : b.beAt p with
    | none => rw [hb] at hr; simp at hr
    | some e' =>
      obtain ⟨e, he, f1, -⟩ := h.beB1 hb
      rw [he]; simp only []; rw [f1]
  · have hm' : (b.world p).isMoving = false := by simpa using hm
    rw [real_nm _ _ hm'] at hr
    rw [blk_nm b.view p hm']
    by_cases ha : (a.world p).isMoving = true
    · rcases h.c3 p ha with e | ⟨id, h1, h2, h3, h4, h5⟩
      · exfalso; rw [e] at hm'; rw [ha] at hm'; cases hm'
      · have hae : a.beAt p = some (a.bes[id]!) := by
          unfold St.beAt; rw [h1]; simp [h2]
        rw [blk_m a p ha, hae]; exact CR_bt h4 hr
    · have ha' : (a.world p).isMoving = false := by simpa using ha
      rw [blk_nm a.view p ha']
      exact CR_bt (h.c2 p ha') hr

theorem Ph.acctK {a b : St} (h : Ph a b) (k : BType → Bool) : AcctK k 0 0 1 a b :=
  acctK_of_pw k 1 (fun p hr => by
      obtain ⟨h1, h2⟩ := realK_split hr
      exact realK_of (h.real h1) (by rw [h.blk h1]; exact h2))
    (fun p hr => h.w (realK_split hr).1)

theorem p3SpecK_mv (n : Nat) (s : St) (hI : Inv s) (hM : MvOK s) (hh : s.handling = false)
    (hs : s.oos = none) (hoos : (ph3 n s).oos = none) (hnz : NZ s (ph3 n s)) (k : BType → Bool) :
    AcctK k 0 0 1 s (ph3 n s) := by
  obtain ⟨hup, hnt, hnp, hms, hml, hlm, hto, -⟩ := hI
  let a : St := { s with tickingBE := true, tickers := s.tickers ++ s.pendingT, pendingT := [] }
  have hl : a.tickers = s.tickers := by
    show s.tickers ++ s.pendingT = s.tickers
    rw [hnp]; simp
  have AI : AInv a a.tickers := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hl]; exact hto.1
    · intro w₁ h1 w₂ h2 id e1 e2 e3
      rw [hl] at h1 h2
      exact hto.2 w₁ h1 w₂ h2 id e1 e2 e3
    · intro id hid hr hl'
      exact hlm id hid hr hl'
  have MV : MvOK a := hM
  have hsum : ((ph3 n s)) = ((tickBlockEntities n).run s).2 := rfl
  have hrun : ((tickBlockEntities n).run s).2 =
      { ((forIn a.tickers [] (tbBody n)).run a).2 with
        tickers := ((forIn a.tickers [] (tbBody n)).run a).1, tickingBE := false } := rfl
  rw [hsum, hrun] at hoos ⊢
  rcases loop_ph n a a.tickers AI MV a.tickers [] [] a rfl (Ph.refl a) (fun _ _ => rfl) with hP | hos
  · have hP' := hP.congr (c := { ((forIn a.tickers [] (tbBody n)).run a).2 with
        tickers := ((forIn a.tickers [] (tbBody n)).run a).1, tickingBE := false }) rfl rfl rfl rfl
    exact hP'.acctK k
  · exfalso
    have : ({ ((forIn a.tickers [] (tbBody n)).run a).2 with
        tickers := ((forIn a.tickers [] (tbBody n)).run a).1, tickingBE := false } : St).oos.isSome = true := hos
    rw [hoos] at this; cases this

end UM.Speed.X

namespace UM.Speed
theorem p3K : P3K := by
  intro n s hI hh hs hoos hnz k
  exact X.p3SpecK_mv n s hI.toInv hI.toInv.movedOK hh hs hoos hnz k
end UM.Speed
#print axioms UM.Speed.p3K
