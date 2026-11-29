/-
  UM.Speed.P2Erase : [E1] `qsSetBlock : QsSetBlock` and [E2] `mbSplit : MbSplit`, plus the variant
  `mbSplit' : MbSplit'` (extra hypothesis `BeOK t`, extra conclusion `BeOK t1`).
  Machinery in P2EraseA..H (namespace UM.Speed.X): `QB` = `Qs` + lazy-clean relation on the BE map;
  `Ok I s` = out of scope, or QB-below the ideal state `I`.
-/
import UM.Speed.P2EraseH

namespace UM.Speed
open UM UM.Speed.X

theorem qsSetBlock : QsSetBlock := by
  intro n site p st fl lim I a hQ _ hb hbe
  rcases setBlock_spec n site p st fl lim a hb hbe with h | h
  · exact Or.inl h
  · right
    have hw : Qs (wr I p st) (wr a p st) := by
      refine ⟨hQ.1, fun q => hQ.2.1 q, fun q => ?_⟩
      show CR (updFun I.world p st q) (updFun a.world p st q)
      by_cases hq : q = p
      · subst hq; simp only [updFun, ↓reduceIte]; exact CR_refl _
      · simp only [updFun, hq, ↓reduceIte]; exact hQ.2.2 q
    exact hw.trans h

/-- the whole statement of E2 at the level of `QB` (before projecting to `Qs`). -/
theorem mbSplit_aux (n : Nat) (p : Pos) (dir : Dir) (sticky ext : Bool) (t : St) (hL : LiveMv t) :
    ((moveBlocks (n+1) p dir sticky ext).run t).2.oos.isSome = true ∨
    (((moveBlocks (n+1) p dir sticky ext).run t).1 = false ∧ Qs t ((moveBlocks (n+1) p dir sticky ext).run t).2) ∨
    (((moveBlocks (n+1) p dir sticky ext).run t).1 = true ∧
      ∃ t1 r, QB t t1 ∧ (ext = true → t1 = t) ∧ resolve t1 p dir ext = some (true, r) ∧
        ((mbCore p dir sticky ext r).run t1).1 = true ∧
        Qs ((mbCore p dir sticky ext r).run t1).2 ((moveBlocks (n+1) p dir sticky ext).run t).2) := by
  have hmb : (moveBlocks (n+1) p dir sticky ext).run t = (mbRest n p dir sticky ext).run (mbPre n p dir ext t) :=
    mb_run n p dir sticky ext t
  have hpre := mbPre_ok n p dir ext t
  have hext0 := hpre.2
  rw [hmb]
  generalize mbPre n p dir ext t = t1 at hpre hext0 ⊢
  have hext : ext = true → t1 = t := hext0
  have hom := mbRest_om n p dir sticky ext t1
  cases hres : resolve t1 p dir ext with
  | none =>
    left
    have : (mbRest n p dir sticky ext).run t1 = (false, ((setOos "resolver fuel").run t1).2) := by
      unfold mbRest
      rw [run_bind']
      have e0 : ((get : M St).run t1).1 = t1 := rfl
      have e1 : ((get : M St).run t1).2 = t1 := rfl
      rw [e0, e1]
      simp only [hres]
      rfl
    rw [this]
    exact setOos_oos _ t1
  | some pr =>
    obtain ⟨b, r⟩ := pr
    cases b with
    | false =>
      have : (mbRest n p dir sticky ext).run t1 = (false, t1) := by
        unfold mbRest
        rw [run_bind']
        have e0 : ((get : M St).run t1).1 = t1 := rfl
        have e1 : ((get : M St).run t1).2 = t1 := rfl
        rw [e0, e1]
        simp only [hres]
        rfl
      rw [this]
      rcases hpre.1 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨rfl, h.qs⟩)
    | true =>
      rcases hpre.1 with h | hq
      · exact Or.inl (hom h)
      · obtain ⟨m1, m2, m3⟩ := mbRest_main n p dir sticky ext t1 r (hq.live hL) hres
        by_cases hf : ((mbRest n p dir sticky ext).run t1).2.oos.isSome = true
        · exact Or.inl hf
        · rcases m1 with h | hq2
          · exact absurd h hf
          · have hv : ((mbCore p dir sticky ext r).run t1).1 = true := by
              cases hv : ((mbCore p dir sticky ext r).run t1).1
              · exact absurd (m3 hv) hf
              · rfl
            exact Or.inr (Or.inr ⟨m2.trans hv, t1, r, hq, hext, hres, hv, hq2.qs⟩)


theorem mbSplit : MbSplit := by
  intro n p dir sticky ext t hL
  rcases mbSplit_aux n p dir sticky ext t hL with h | h | ⟨hv, t1, r, hq, hext, hres, hc, hq2⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨hv, t1, r, hq.qs, hext, hq.live hL, hres, hc, hq2⟩)

/-- [E2'] variant with the block-entity map sanity `BeOK` carried through to the resolve-time state. -/
def MbSplit' : Prop :=
  ∀ n p dir sticky ext (t : St), LiveMv t → BeOK t →
    ((moveBlocks (n+1) p dir sticky ext).run t).2.oos.isSome = true ∨
    (((moveBlocks (n+1) p dir sticky ext).run t).1 = false ∧ Qs t ((moveBlocks (n+1) p dir sticky ext).run t).2) ∨
    (((moveBlocks (n+1) p dir sticky ext).run t).1 = true ∧
      ∃ t1 r, Qs t t1 ∧ (ext = true → t1 = t) ∧ LiveMv t1 ∧ BeOK t1 ∧ resolve t1 p dir ext = some (true, r) ∧
        ((mbCore p dir sticky ext r).run t1).1 = true ∧
        Qs ((mbCore p dir sticky ext r).run t1).2 ((moveBlocks (n+1) p dir sticky ext).run t).2)

theorem mbSplit' : MbSplit' := by
  intro n p dir sticky ext t hL hB
  rcases mbSplit_aux n p dir sticky ext t hL with h | h | ⟨hv, t1, r, hq, hext, hres, hc, hq2⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨hv, t1, r, hq.qs, hext, hq.live hL, hq.beOK hB, hres, hc, hq2⟩)

end UM.Speed

#print axioms UM.Speed.qsSetBlock
#print axioms UM.Speed.mbSplit
#print axioms UM.Speed.mbSplit'
