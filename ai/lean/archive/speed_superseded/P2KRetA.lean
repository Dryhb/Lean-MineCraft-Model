/-
  UM.Speed.P2KRetA : K-version of AV_rel with weight-neutral vanishing cells (`NW`), and the retraction prefix
  with the bookkeeping the class accounting needs (block type of the retracting base, NW of the head cell).
-/
import UM.Speed.P2KEv
import UM.Speed.P2RetFinal
import UM.Speed.InvLow

namespace UM.Speed.Ret
open UM UM.Speed

/-- the cell contributes no weight to a piston looking at it. -/
def NW (V : View) (z : Pos) : Prop :=
  ∀ s f b, V.world z = .moving s f → V.be z = some b → (b.source = true ∨ b.extending = false ∨ realBS b.moved = false)

theorem NW_nm {V : View} {z : Pos} (h : ∀ s f, V.world z ≠ .moving s f) : NW V z :=
  fun s f _ hw _ => absurd hw (h s f)

theorem NW_none {V : View} {z : Pos} (h : V.be z = none) : NW V z :=
  fun _ _ b _ hb => by rw [h] at hb; cases hb

theorem NW_of_NC {V : View} {z : Pos} (h : NC V z) : NW V z := by
  intro s f b hw hb
  have := h s f hw
  unfold View.real at this
  rw [hw, hb] at this
  right; right; simpa using this

theorem NW_air {V : View} {z : Pos} (h : V.world z = .air) : NW V z :=
  NW_nm (fun s f e => by rw [h] at e; cases e)

theorem cr_cell2W {Va Vb : View} (q : Pos) (hc : CR (Va.world q) (Vb.world q)) (hbq : Va.be q = Vb.be q)
    (hz : ∀ z, (CR (Va.world z) (Vb.world z) ∧ Va.be z = Vb.be z) ∨ NW Va z) :
    (Vb.real q = true → Va.real q = true) ∧ (Vb.real q = true → Va.w q ≤ Vb.w q) := by
  by_cases hm : ∃ s f, Vb.world q = .moving s f
  · obtain ⟨s, f, hy⟩ := hm
    have hx : Va.world q = .moving s f := by
      have := CR_moving hc (by rw [hy]; rfl); rw [hy] at this; exact this
    have e1 : Va.real q = Vb.real q := by simp [View.real, hx, hy, hbq]
    have e2 : Va.w q = Vb.w q := by simp [View.w, hx, hy, hbq]
    exact ⟨fun h => e1 ▸ h, fun _ => e2 ▸ Nat.le_refl _⟩
  · have hnm : ∀ s f, Vb.world q ≠ .moving s f := fun s f h => hm ⟨s, f, h⟩
    have hrb : Vb.real q = realBS (Vb.world q) := real_of_nonmoving _ _ hnm
    have hxy : Va.world q = Vb.world q ∨
        ((Va.world q).btype = (Vb.world q).btype ∧
          ((Va.world q).btype = .observer ∨ (Va.world q).btype = .lamp ∨ (Va.world q).btype = .noteBlock)) ∨
        (RA (Va.world q) ∧ Vb.world q = .air) := hc
    refine ⟨fun hr => ?_, fun hr => ?_⟩
    · rw [hrb] at hr
      rcases hxy with h | ⟨e, c⟩ | ⟨r, h⟩
      · rw [real_of_nonmoving _ _ (by rw [h]; exact hnm), h]; exact hr
      · obtain ⟨n1, n2, n3⟩ := cls_not_moving c
        rw [real_of_nonmoving _ _ n1]; exact n3
      · rw [h] at hr; simp [realBS] at hr
    · rw [hrb] at hr
      by_cases he : ∃ s f, Vb.world q = .piston s f true
      · obtain ⟨s, f, hy⟩ := he
        have hx : Va.world q = Vb.world q := by
          rcases hxy with h | ⟨e, c⟩ | ⟨r, h⟩
          · exact h
          · exfalso; rw [hy] at e; rcases c with c | c | c <;> rw [c] at e <;> cases s <;> simp [BS.btype] at e
          · rw [hy] at h; cases h
        rw [hy] at hx
        rcases hz (q.rel f 2) with ⟨hz1, hz2⟩ | hnc
        · by_cases hzm : ∃ s' f', Vb.world (q.rel f 2) = .moving s' f'
          · obtain ⟨s', f', hzy⟩ := hzm
            have hzx : Va.world (q.rel f 2) = Vb.world (q.rel f 2) := CR_moving hz1 (by rw [hzy]; rfl)
            have : Va.w q = Vb.w q := by
              simp only [View.w, hx, hy]
              rw [hzx, hz2]
            exact this ▸ Nat.le_refl _
          · have hzn : ∀ s' f', Va.world (q.rel f 2) ≠ .moving s' f' := by
              intro s' f' h
              have := CR_hasBE hz1 (by rw [h]; rfl)
              rw [h] at this
              exact hzm ⟨s', f', this⟩
            have h0 : Va.w q = 0 := by
              simp only [View.w, hx]
              cases hh : Va.world (q.rel f 2) with
              | moving s' f' => exact absurd hh (hzn s' f')
              | _ => simp
            omega
        · have h0 : Va.w q = 0 := by
            simp only [View.w, hx]
            cases hh : Va.world (q.rel f 2) with
            | moving s' f' =>
              cases hb : Va.be (q.rel f 2) with
              | none => simp
              | some b =>
                have := hnc s' f' b hh hb
                rcases this with h | h | h <;> simp [h]
            | _ => simp
          omega
      · have h0 : Va.w q = 0 := by
          apply w_zero_of
          · intro s f h
            rcases hxy with h' | ⟨e, c⟩ | ⟨r, h'⟩
            · rw [h] at h'; exact hnm s f h'.symm
            · rw [h] at e c; simp [BS.btype] at e c
            · rw [h] at r; rcases r with r | ⟨a, b, c, r⟩ | ⟨a, b, r⟩ <;> cases r
          · intro s f h
            rcases hxy with h' | ⟨e', c⟩ | ⟨r, h'⟩
            · rw [h] at h'; exact he ⟨s, f, h'.symm⟩
            · rw [h] at c; cases s <;> simp [BS.btype] at c
            · rw [h'] at hr; simp [realBS] at hr
        omega


theorem cr_cell2KW (k : BType → Bool) {Va Vb : View} (q : Pos) (hc : CR (Va.world q) (Vb.world q))
    (hbq : Va.be q = Vb.be q)
    (hz : ∀ z, (CR (Va.world z) (Vb.world z) ∧ Va.be z = Vb.be z) ∨ NW Va z) :
    (Vb.realK k q = true → Va.realK k q = true) ∧ (Vb.realK k q = true → Va.w q ≤ Vb.w q) :=
  ⟨fun h => realK_of_cr hc hbq h, fun h => (cr_cell2W q hc hbq hz).2 (realK_real h)⟩

/-- all cells but `p` change quietly or become empty (weight-neutrally); the cell `p` is edited. -/
theorem AVK_rel (k : BType → Bool) (Va Vb : View) (p : Pos) (G : Nat)
    (hrel : ∀ q, q ≠ p → (CR (Va.world q) (Vb.world q) ∧ Va.be q = Vb.be q) ∨
      (Vb.world q = .air ∧ Vb.be q = none ∧ NW Va q))
    (hp0 : NW Va p)
    (hp : Vb.realK k p = true → Va.realK k p = true ∧ Va.w p + G ≤ Vb.w p)
    (hG : 0 < G → Vb.realK k p = true) : AVK k 0 G Va Vb := by
  have h1 : ∀ q, Vb.realK k q = true → Va.realK k q = true := by
    intro q hq
    by_cases hqp : q = p
    · subst hqp; exact (hp hq).1
    · rcases hrel q hqp with ⟨hc, hb⟩ | ⟨hw, _, _⟩
      · exact realK_of_cr hc hb hq
      · simp [View.realK, real_air hw] at hq
  by_cases hnl : ∀ q, Va.realK k q = true → Vb.realK k q = true
  · refine AVK_pt k Va Vb p G h1 ?_ hG
    intro q hq
    by_cases hqp : q = p
    · subst hqp; simp; exact (hp hq).2
    · simp only [hqp, ite_false, Nat.add_zero]
      have hz : ∀ z, (CR (Va.world z) (Vb.world z) ∧ Va.be z = Vb.be z) ∨ NW Va z := by
        intro z
        by_cases hzp : z = p
        · subst hzp; exact Or.inr hp0
        · rcases hrel z hzp with h | ⟨_, _, h⟩
          · exact Or.inl h
          · exact Or.inr h
      rcases hrel q hqp with ⟨hc, hb⟩ | ⟨hw, _, _⟩
      · exact (cr_cell2KW k q hc hb hz).2 hq
      · simp [View.realK, real_air hw] at hq
  · have : ∃ q, Va.realK k q = true ∧ ¬ Vb.realK k q = true := by
      refine Classical.byContradiction fun hc => hnl fun q hq => ?_
      refine Classical.byContradiction fun hq' => hc ⟨q, hq, hq'⟩
    obtain ⟨q, hq, hq'⟩ := this
    exact AVK_loss k Va Vb q 0 G h1 hq (by simpa using hq')

end UM.Speed.Ret
