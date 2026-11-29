/-
  UM.RowTriple : the triple-row lemma `RowBoundTriple` follows from the single-row lemma `RowBoundSingle`.

  Idea: the triple row (dy,dz) = (1,0) consists of the three offsets (dx,1,0), dx in {-1,0,1}, and
      cuts(X,(1,0),N) = sum_dx cuts_dx(X,N).
  For each dx, the unimodular shear  L_dx(x,y,z) = (x - dx*y, y, y + z)  fixes ex, is injective and maps the
  offset (dx,1,0) to (0,1,1), an offset of the SINGLE row (1,1). Applying L_dx to all positions and attributing
  only the acts cut by X at offset (dx,1,0) (all others become boundary acts, bnd := acts.length) gives a new
  GeomTrace `shear T X dx` with the same acts and pushes, whose single-row count at (1,1) is cuts_dx(X,N).
  RowBoundSingle there gives 3 cuts_dx + 3 pushes <= N + rowK C; summing over dx gives the triple bound.
-/
import UM.PassLemma
import UM.RowSingle

namespace UM.Myren

/-- the shear L_d(x,y,z) = (x - d y, y, y + z) -/
def shearV (d : Int) (v : V3) : V3 := ⟨v.x - d * v.y, v.y, v.y + v.z⟩

theorem shearV_add (d : Int) (a b : V3) : shearV d (a.add b) = (shearV d a).add (shearV d b) := by
  cases a; cases b
  rename_i x1 y1 z1 x2 y2 z2
  simp only [shearV, V3.add, V3.mk.injEq, Int.mul_add]
  generalize d * y1 = u
  generalize d * y2 = w
  exact ⟨by omega, trivial, by omega⟩

theorem shearV_ex (d : Int) : shearV d ex = ex := by
  simp [shearV, ex]

theorem shearV_inj (d : Int) (a b : V3) (h : shearV d a = shearV d b) : a = b := by
  cases a; cases b
  simp only [shearV, V3.mk.injEq] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  subst h2
  exact ⟨by omega, rfl, by omega⟩

theorem shearV_off (d : Int) : shearV d ⟨d, 1, 0⟩ = ⟨0, 1, 1⟩ := by
  simp [shearV]

/-- the sheared trace: positions mapped by L_d, only the acts cut by X at offset (d,1,0) attributed -/
def shearT (T : GeomTrace) (X : Fin T.C) (d : Int) : GeomTrace where
  C := T.C
  pos b t := shearV d (T.pos b t)
  acts := T.acts
  limit := T.limit
  move b t := by
    rcases T.stepX b t with h | h
    · rw [h]; have := T.move b t; rw [h] at this; exact Nat.le_trans (Nat.le_of_eq (by
        cases T.pos b t; simp [V3.sub, V3.norm1])) (Nat.zero_le _)
    · have hm := T.move b t
      rw [h] at hm ⊢
      rw [shearV_add, shearV_ex]
      have e : ∀ v : V3, ((v.add ex).sub v).norm1 = 1 := by
        intro v; cases v
        simp [V3.add, V3.sub, V3.norm1, ex]
        rw [show ∀ x : Int, x + 1 - x = 1 from fun x => by omega]; rfl
      rw [e] at hm ⊢; exact hm
  busy := T.busy
  isPiston := T.isPiston
  pusherPiston := T.pusherPiston
  stepX b t := by
    rcases T.stepX b t with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h, shearV_add, shearV_ex])
  pushMove a ha b hb := by
    show shearV d (T.pos b (a.time + 1)) = (shearV d (T.pos b a.time)).add ex
    rw [T.pushMove a ha b hb, shearV_add, shearV_ex]
  inj t b b' h := T.inj t b b' (shearV_inj d _ _ h)
  retr := T.retr
  retr_ge := T.retr_ge
  F1 a ha s h1 h2 := by
    show shearV d (T.pos a.pusher (s + 1)) = shearV d (T.pos a.pusher s)
    rw [T.F1 a ha s h1 h2]
  disj := T.disj
  att a := T.att a && decide (T.cutter a = X) && decide (T.offs a = ⟨d, 1, 0⟩)
  bnd := T.acts.length
  attBnd := List.length_filter_le _ _
  cutter := T.cutter
  offs a := shearV d (T.offs a)
  cutT := T.cutT
  F2 a ha h := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hat, _⟩, ho⟩ := h
    obtain ⟨hnp, _, h1, h2, h3, h4⟩ := T.F2 a ha hat
    refine ⟨hnp, ?_, h1, h2, ?_, ?_⟩
    · rw [ho, shearV_off]; simp [N0]
    · show shearV d (T.pos (T.cutter a) (T.cutT a)) = (shearV d (T.pos a.pusher (T.cutT a))).add (shearV d (T.offs a))
      rw [h3, shearV_add]
    · show shearV d (T.pos (T.cutter a) (T.cutT a + 1)) = (shearV d (T.pos (T.cutter a) (T.cutT a))).add ex
      rw [h4, shearV_add, shearV_ex]

/-- length of a filter splits along a pointwise 3-way split of the indicator -/
theorem rt_len3 {α : Type} (l : List α) (p q r s : α → Bool)
    (h : ∀ a ∈ l, (if p a then 1 else 0) = (if q a then 1 else 0) + (if r a then 1 else 0) + (if s a then 1 else 0)) :
    (l.filter p).length = (l.filter q).length + (l.filter r).length + (l.filter s).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have ih' := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [List.filter_cons]
    revert hx
    cases p x <;> cases q x <;> cases r x <;> cases s x <;> simp <;> omega

theorem rt_filter3 {α : Type} (l : List α) (p1 p2 p3 : α → Bool) :
    ((l.filter p1).filter p2).filter p3 = l.filter (fun a => p1 a && p2 a && p3 a) := by
  simp only [List.filter_filter]; congr 1; funext a; cases p1 a <;> cases p2 a <;> cases p3 a <;> rfl

/-- the shear's single-row count at (1,1) is the count of X's cuts at offset (d,1,0) -/
theorem shear_cuts (T : GeomTrace) (X : Fin T.C) (d : Int) (N : Nat) :
    (shearT T X d).cuts X (1, 1) N =
      ((T.AN N).filter (fun a => T.att a && decide (T.cutter a = X) && decide (T.offs a = ⟨d, 1, 0⟩))).length := by
  unfold GeomTrace.cuts
  rw [rt_filter3]
  show ((T.AN N).filter _).length = _
  congr 1
  apply List.filter_congr
  intro a _
  show ((T.att a && decide (T.cutter a = X) && decide (T.offs a = ⟨d, 1, 0⟩)) && decide (T.cutter a = X) &&
      decide (((shearV d (T.offs a)).y, (shearV d (T.offs a)).z) = ((1 : Int), (1 : Int)))) = _
  by_cases ho : T.offs a = ⟨d, 1, 0⟩
  · rw [ho, shearV_off]; cases T.att a <;> cases decide (T.cutter a = X) <;> simp
  · simp [ho]

theorem rowBoundTriple_of_single (hS : RowBoundSingle) : RowBoundTriple := by
  intro T X N hX
  have hsplit : T.cuts X tripleRow N =
      ((T.AN N).filter (fun a => T.att a && decide (T.cutter a = X) && decide (T.offs a = ⟨-1, 1, 0⟩))).length +
      ((T.AN N).filter (fun a => T.att a && decide (T.cutter a = X) && decide (T.offs a = ⟨0, 1, 0⟩))).length +
      ((T.AN N).filter (fun a => T.att a && decide (T.cutter a = X) && decide (T.offs a = ⟨1, 1, 0⟩))).length := by
    unfold GeomTrace.cuts
    rw [rt_filter3]
    apply rt_len3
    intro a ha
    have hmem : a ∈ T.acts := (List.mem_filter.1 ha).1
    show (if (T.att a && decide (T.cutter a = X) && decide (((T.offs a).y, (T.offs a).z) = tripleRow)) = true
        then 1 else 0) = _
    cases hat : T.att a
    · simp
    · have hN := (T.F2 a hmem hat).2.1
      generalize T.offs a = o at hN ⊢
      simp only [N0, List.mem_cons, List.not_mem_nil, or_false] at hN
      cases decide (T.cutter a = X) <;>
        rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h1 := hS (shearT T X (-1)) X (1, 1) N hX (by decide)
  have h2 := hS (shearT T X 0) X (1, 1) N hX (by decide)
  have h3 := hS (shearT T X 1) X (1, 1) N hX (by decide)
  rw [shear_cuts] at h1 h2 h3
  have e : ∀ d, (shearT T X d).pushes X N = T.pushes X N := fun _ => rfl
  have ec : ∀ d, rowK (shearT T X d).C = rowK T.C := fun _ => rfl
  rw [e, ec] at h1 h2 h3
  omega

/-- The triple-row lemma, unconditionally. -/
theorem rowBoundTriple : RowBoundTriple := rowBoundTriple_of_single rowBoundSingle

end UM.Myren
