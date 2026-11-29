import UM.Speed.P3Loop
import UM.Speed.Spec
namespace UM.Speed.X
open UM UM.Speed

def Ph.congr {a b c : St} (h : Ph a b) (e1 : c.bes = b.bes) (e2 : c.beMap = b.beMap) (e3 : c.wr = b.wr)
    (e4 : c.world = b.world) : Ph a c := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [e1]; exact s1
  · simp only [e3]; exact s2
  · simp only [e2, e1]; exact s3
  · simp only [e1]; exact s4
  · simp only [e4]; exact s5
  · simp only [e4]; exact s6
  · simp only [e4]; exact s7

/-- P3 for states whose block entities never carry a moving piston as their block (`MvOK`). -/
theorem p3Spec_mv (n : Nat) (s : St) (hI : Inv s) (hM : MvOK s) (hh : s.handling = false)
    (hs : s.oos = none) (hoos : (ph3 n s).oos = none) (hnz : NZ s (ph3 n s)) : Acct 0 0 1 s (ph3 n s) := by
  obtain ⟨hup, hnt, hnp, hms, hml, hlm, hto, -⟩ := hI
  -- the start state of the loop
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
    exact acct_of_pw 1 (fun p hr => hP'.real hr) (fun p hr => hP'.w hr)
  · exfalso
    have : ({ ((forIn a.tickers [] (tbBody n)).run a).2 with
        tickers := ((forIn a.tickers [] (tbBody n)).run a).1, tickingBE := false } : St).oos.isSome = true := hos
    rw [hoos] at this; cases this

end UM.Speed.X

namespace UM.Speed
/-- P3 under the extra hypothesis that every `Inv` state satisfies `MvOK`. -/
theorem p3Spec : P3Spec := by
  intro n s hI hh hs hoos hnz
  exact X.p3Spec_mv n s hI hI.movedOK hh hs hoos hnz
end UM.Speed
#print axioms UM.Speed.p3Spec
