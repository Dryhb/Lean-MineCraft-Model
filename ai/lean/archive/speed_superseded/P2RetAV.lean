import UM.Speed.P2Core

namespace UM.Speed.Ret
open UM UM.Speed

theorem cr_real {Va Vb : View} {q : Pos} (hc : CR (Va.world q) (Vb.world q)) (hbq : Va.be q = Vb.be q) :
    Vb.real q = true → Va.real q = true := by
  by_cases hm : ∃ s f, Vb.world q = .moving s f
  · obtain ⟨s, f, hy⟩ := hm
    have hx : Va.world q = .moving s f := by
      have := CR_moving hc (by rw [hy]; rfl); rw [hy] at this; exact this
    have e1 : Va.real q = Vb.real q := by simp [View.real, hx, hy, hbq]
    exact fun h => e1 ▸ h
  · have hnm : ∀ s f, Vb.world q ≠ .moving s f := fun s f h => hm ⟨s, f, h⟩
    have hrb : Vb.real q = realBS (Vb.world q) := real_of_nonmoving _ _ hnm
    have hxy : Va.world q = Vb.world q ∨
        ((Va.world q).btype = (Vb.world q).btype ∧
          ((Va.world q).btype = .observer ∨ (Va.world q).btype = .lamp ∨ (Va.world q).btype = .noteBlock)) ∨
        (RA (Va.world q) ∧ Vb.world q = .air) := hc
    intro hr
    rw [hrb] at hr
    rcases hxy with h | ⟨e, c⟩ | ⟨r, h⟩
    · rw [real_of_nonmoving _ _ (by rw [h]; exact hnm), h]; exact hr
    · obtain ⟨n1, n2, n3⟩ := cls_not_moving c
      rw [real_of_nonmoving _ _ n1]; exact n3
    · rw [h] at hr; simp [realBS] at hr

theorem real_air {V : View} {q : Pos} (h : V.world q = .air) : V.real q = false := by
  unfold View.real; rw [h]; rfl

/-- all cells but `p` change quietly or become empty; the cell `p` is edited. -/
theorem AV_rel (Va Vb : View) (p : Pos) (G : Nat)
    (hrel : ∀ q, q ≠ p → (CR (Va.world q) (Vb.world q) ∧ Va.be q = Vb.be q) ∨ (Vb.world q = .air ∧ Vb.be q = none))
    (hp0 : NC Va p)
    (hp : Vb.real p = true → Va.real p = true ∧ Va.w p + G ≤ Vb.w p)
    (hG : 0 < G → Vb.real p = true) : AV 0 G Va Vb := by
  have h1 : ∀ q, Vb.real q = true → Va.real q = true := by
    intro q hq
    by_cases hqp : q = p
    · subst hqp; exact (hp hq).1
    · rcases hrel q hqp with ⟨hc, hb⟩ | ⟨hw, _⟩
      · exact cr_real hc hb hq
      · rw [real_air hw] at hq; cases hq
  by_cases hnl : ∀ q, Va.real q = true → Vb.real q = true
  · refine AV_pt Va Vb p G h1 ?_ hG
    intro q hq
    by_cases hqp : q = p
    · subst hqp; simp; exact (hp hq).2
    · simp only [hqp, ite_false, Nat.add_zero]
      have hz : ∀ z, (CR (Va.world z) (Vb.world z) ∧ Va.be z = Vb.be z) ∨ NC Va z := by
        intro z
        by_cases hzp : z = p
        · subst hzp; exact Or.inr hp0
        · rcases hrel z hzp with h | ⟨hw, _⟩
          · exact Or.inl h
          · refine Or.inr (fun s f _ => ?_)
            by_cases hr : Va.real z = true
            · have := hnl z hr; rw [real_air hw] at this; cases this
            · simpa using hr
      rcases hrel q hqp with ⟨hc, hb⟩ | ⟨hw, _⟩
      · exact (cr_cell2 q hc hb hz).2 hq
      · rw [real_air hw] at hq; cases hq
  · have : ∃ q, Va.real q = true ∧ ¬ Vb.real q = true := by
      refine Classical.byContradiction fun hc => hnl fun q hq => ?_
      refine Classical.byContradiction fun hq' => hc ⟨q, hq, hq'⟩
    obtain ⟨q, hq, hq'⟩ := this
    exact AV_loss Va Vb q 0 G h1 hq (by simpa using hq')

end UM.Speed.Ret
