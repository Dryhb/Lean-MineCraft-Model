import UM.Speed.Quiet
namespace UM.Speed.X
open UM UM.Speed

/-- Qs plus: ticker wrappers only ever become `none`; the BE map only loses entries of removed BEs (lazy cleaning). -/
def Qx (a b : St) : Prop :=
  Qs a b ∧ (∀ w : Nat, b.wr[w]! = (none : Option Nat) ∨ b.wr[w]! = a.wr[w]!) ∧
  ∀ p, b.beMap p = a.beMap p ∨ (b.beMap p = none ∧ ∀ id, a.beMap p = some id → a.bes[id]!.removed = true)

theorem Qx.refl (a : St) : Qx a a := ⟨Qs.refl a, fun _ => Or.inr rfl, fun _ => Or.inl rfl⟩
theorem Qx.trans {a b c : St} (h1 : Qx a b) (h2 : Qx b c) : Qx a c := by
  refine ⟨h1.1.trans h2.1, fun w => ?_, fun p => ?_⟩
  · rcases h2.2.1 w with h | h
    · exact Or.inl h
    · rcases h1.2.1 w with h' | h'
      · exact Or.inl (h.trans h')
      · exact Or.inr (h.trans h')
  · rcases h2.2.2 p with h | ⟨h, h2'⟩
    · rcases h1.2.2 p with h' | ⟨h', h1'⟩
      · exact Or.inl (h.trans h')
      · exact Or.inr ⟨h.trans h', h1'⟩
    · rcases h1.2.2 p with h' | ⟨h', h1'⟩
      · refine Or.inr ⟨h, fun id hid => ?_⟩
        have := h2' id (h'.trans hid)
        rw [h1.1.1] at this; exact this
      · exact Or.inr ⟨h, h1'⟩
theorem Qx.of_same {a b : St} (h1 : b.bes = a.bes) (h2 : b.beMap = a.beMap) (h3 : b.world = a.world)
    (h4 : b.wr = a.wr) : Qx a b :=
  ⟨Qs.of_same h1 h2 h3, fun w => Or.inr (by rw [h4]), fun p => Or.inl (by rw [h2])⟩

/-! ## Hoare-style rules -/
def Sq {α} (P : St → Prop) (m : M α) : Prop := ∀ s, P s → Qx s (m.run s).2

theorem Sq.mono {α} {P P' : St → Prop} {m : M α} (h : ∀ s, P s → P' s) (hm : Sq P' m) : Sq P m :=
  fun s hs => hm s (h s hs)

theorem Sq_pure {α} (P) (x : α) : Sq P (pure x : M α) := fun s _ => Qx.refl s

theorem Sq_bind {α β} {P : St → Prop} {m : M α} {f : α → M β} (hm : Sq P m)
    (hf : ∀ x, Sq (fun s1 => ∃ s, P s ∧ Qx s s1) (f x)) : Sq P (m >>= f) := by
  intro s hs
  show Qx s ((f (m.run s).1).run (m.run s).2).2
  exact (hm s hs).trans (hf _ _ ⟨s, hs, hm s hs⟩)

theorem Sq_bind_K {α β} {P : St → Prop} {m : M α} {f : α → M β} (K : α → St → St → Prop)
    (hm : ∀ s, P s → Qx s (m.run s).2 ∧ K (m.run s).1 s (m.run s).2)
    (hf : ∀ x, Sq (fun s1 => ∃ s, P s ∧ Qx s s1 ∧ K x s s1) (f x)) : Sq P (m >>= f) := by
  intro s hs
  show Qx s ((f (m.run s).1).run (m.run s).2).2
  exact (hm s hs).1.trans (hf _ _ ⟨s, hs, (hm s hs).1, (hm s hs).2⟩)

theorem Sq_getS {α} {P : St → Prop} (p : Pos) {f : BS → M α}
    (hf : ∀ x, Sq (fun s => P s ∧ s.world p = x) (f x)) : Sq P (getS p >>= f) :=
  fun s hs => hf _ s ⟨hs, rfl⟩

theorem Sq_get {α} {P : St → Prop} {f : St → M α}
    (hf : ∀ x, Sq (fun s => P s ∧ s = x) (f x)) : Sq P (get >>= f) :=
  fun s hs => hf _ s ⟨hs, rfl⟩

theorem Sq_modify {P : St → Prop} {g : St → St} (h : ∀ s, P s → Qx s (g s)) : Sq P (modify g) :=
  fun s hs => h s hs

theorem Sq_ite {α} {P : St → Prop} {c : Prop} [Decidable c] {m1 m2 : M α}
    (h1 : Sq (fun s => P s ∧ c) m1) (h2 : Sq (fun s => P s ∧ ¬ c) m2) : Sq P (if c then m1 else m2) := by
  intro s hs; by_cases hc : c
  · simp only [hc, ite_true]; exact h1 s ⟨hs, hc⟩
  · simp only [hc, ite_false]; exact h2 s ⟨hs, hc⟩

theorem Sq_forIn {α β} (l : List α) (b : β) {f : α → β → M (ForInStep β)}
    (hf : ∀ a b, Sq (fun _ => True) (f a b)) : Sq (fun _ => True) (forIn l b f) := by
  induction l generalizing b with
  | nil => simp only [List.forIn_nil]; exact Sq_pure _ _
  | cons a l ih =>
    rw [List.forIn_cons]
    refine Sq_bind (hf a b) fun x => ?_
    cases x with
    | done b => exact Sq.mono (fun _ _ => trivial) (Sq_pure _ _)
    | yield b => exact Sq.mono (fun _ _ => trivial) (ih b)

theorem Sq_true {α} {P : St → Prop} {m : M α} (h : Sq (fun _ => True) m) : Sq P m :=
  Sq.mono (fun _ _ => trivial) h

/-! ## primitives -/
theorem Sq_setOos (r) : Sq (fun _ => True) (setOos r) := by
  intro s _
  unfold setOos
  show Qx s (if s.oos.isNone then { s with oos := some r } else s)
  split <;> exact Qx.of_same rfl rfl rfl rfl

theorem Sq_outOfFuel {α} [Inhabited α] : Sq (fun _ => True) (outOfFuel : M α) := by
  unfold outOfFuel
  refine Sq_bind (Sq_setOos _) fun _ => Sq_true (Sq_pure _ _)

theorem Sq_scheduleTick (p t d) : Sq (fun _ => True) (scheduleTick p t d) :=
  fun s _ => Qx.of_same rfl rfl rfl rfl

theorem Sq_blockEvent (e) : Sq (fun _ => True) (blockEvent e) :=
  fun s _ => Qx.of_same rfl rfl rfl rfl

theorem Sq_getBE (p) : Sq (fun _ => True) (getBE p) := by
  unfold getBE
  refine Sq_get fun x => ?_
  intro s hs
  obtain ⟨-, rfl⟩ := hs
  cases h : s.beMap p with
  | none => simp only [h]; exact Qx.refl s
  | some id =>
    simp only [h]
    by_cases hr : s.bes[id]!.removed = true
    · simp only [hr, ite_true]
      change Qx s { s with beMap := updFun s.beMap p none }
      refine ⟨⟨rfl, fun q => ?_, fun q => CR_refl _⟩, fun w => Or.inr rfl, fun q => ?_⟩
      · by_cases hq : q = p
        · subst hq; simp [St.beAt, updFun, h, hr]
        · simp [St.beAt, updFun, hq]
      · by_cases hq : q = p
        · subst hq; exact Or.inr ⟨by simp [updFun], fun id' hid => by rw [h] at hid; cases hid; exact hr⟩
        · exact Or.inl (by simp [updFun, hq])
    · simp only [hr, ite_false]; exact Qx.refl s

theorem Sq_beOf (id) : Sq (fun _ => True) (beOf id) := fun s _ => Qx.refl s


theorem getA' {α} (f : St → M α) (s : St) : StateT.run (get >>= f : M α) s = (f s).run s := rfl

theorem updateShape_spec (st : BS) (p : Pos) (d : Dir) (np : Pos) (ns : BS) (s : St) :
    CR st ((updateShape st p d np ns).run s).1 ∧ ((updateShape st p d np ns).run s).2.world = s.world ∧
      ((updateShape st p d np ns).run s).2.bes = s.bes ∧ ((updateShape st p d np ns).run s).2.beMap = s.beMap ∧
      ((updateShape st p d np ns).run s).2.wr = s.wr := by
  unfold updateShape
  cases st <;> first | exact ⟨CR_refl _, rfl, rfl, rfl, rfl⟩ | skip
  · rename_i f pw
    cases pw
    · by_cases h : (f == d && !s.hasTick p BType.observer) = true
      · simp only [getA', h, ite_true]; refine ⟨CR_refl _, ?_, ?_, ?_, ?_⟩ <;> rfl
      · simp only [getA', h]; refine ⟨CR_refl _, ?_, ?_, ?_, ?_⟩ <;> rfl
    · exact ⟨CR_refl _, rfl, rfl, rfl, rfl⟩
  · rename_i i k pw
    by_cases h : (d.axis == Axis.y) = true
    · simp only [getA', h, ite_true]; refine ⟨Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩), ?_, ?_, ?_, ?_⟩ <;> rfl
    · simp only [getA', h]; refine ⟨CR_refl _, ?_, ?_, ?_, ?_⟩ <;> rfl
  · rename_i a b c
    by_cases h : (d.opp == (BS.head a b c).facing && !s.headSurvives (BS.head a b c) p) = true
    · simp only [getA', h, ite_true]; refine ⟨Or.inr (Or.inr ⟨Or.inr (Or.inl ⟨a,b,c,rfl⟩), rfl⟩), ?_, ?_, ?_, ?_⟩ <;> rfl
    · simp only [getA', h]; refine ⟨CR_refl _, ?_, ?_, ?_, ?_⟩ <;> rfl

abbrev Sq0 {α} (m : M α) : Prop := Sq (fun _ => True) m

theorem Sq0_bind {α β} {m : M α} {f : α → M β} (hm : Sq0 m) (hf : ∀ x, Sq0 (f x)) : Sq0 (m >>= f) :=
  Sq_bind hm fun x => Sq_true (hf x)
theorem Sq0_pure {α} (x : α) : Sq0 (pure x : M α) := Sq_pure _ _
theorem Sq0_get : Sq0 (get : M St) := fun s _ => Qx.refl s
theorem Sq0_getS (p) : Sq0 (getS p) := fun s _ => Qx.refl s
theorem Sq0_modify {g : St → St} (h : ∀ s, Qx s (g s)) : Sq0 (modify g) := fun s _ => h s
theorem Sq0_forM {α} (l : List α) (f : α → M Unit) (hf : ∀ a, Sq0 (f a)) : Sq0 (l.forM f) := by
  induction l with
  | nil => exact Sq0_pure ()
  | cons a l ih => exact Sq0_bind (m := f a) (f := fun _ => l.forM f) (hf a) fun _ => ih

structure SQ (n : Nat) : Prop where
  setBlock : ∀ site p st fl lim, Sq (fun s => CR (s.world p) st) (setBlock n site p st fl lim)
  chunkSet : ∀ site p st fl, Sq (fun s => CR (s.world p) st) (chunkSet n site p st fl)
  onPlace : ∀ st p old mv, Sq (fun s => (s.world p).btype = st.btype) (onPlace n st p old mv)
  affectRemoval : ∀ st p mv, Sq (fun _ => True) (affectRemoval n st p mv)
  neighborChanged : ∀ st p src mv, Sq (fun s => s.world p = st) (neighborChanged n st p src mv)
  updateOrDestroy : ∀ old new p fl lim, Sq (fun s => CR (s.world p) new) (updateOrDestroy n old new p fl lim)
  destroyBlock : ∀ p d lim, Sq (fun s => RA (s.world p)) (destroyBlock n p d lim)
  updateNeighborsAt : ∀ p t, Sq (fun _ => True) (updateNeighborsAt n p t)
  updateNeighbourShapes : ∀ st p fl lim, Sq (fun _ => True) (updateNeighbourShapes n st p fl lim)
  addAndRun : ∀ u, Sq (fun _ => True) (addAndRun n u)
  runUpdates : Sq (fun _ => True) (runUpdates n)
  innerRun : Sq (fun _ => True) (innerRun n)
  runNext : ∀ u, Sq (fun _ => True) (runNext n u)
  updateNeighborsInFront : ∀ p st, Sq (fun _ => True) (updateNeighborsInFront n p st)
  checkIfExtend : ∀ p st, Sq (fun _ => True) (checkIfExtend n p st)
  blockTick : ∀ p t, Sq (fun _ => True) (blockTick n p t)

theorem SQ.zero : SQ 0 := by
  have h : ∀ {α} [Inhabited α] (P : St → Prop), Sq P (outOfFuel : M α) := fun P => Sq_true Sq_outOfFuel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp only [UM.setBlock, UM.chunkSet, UM.onPlace, UM.affectRemoval, UM.neighborChanged, UM.updateOrDestroy, UM.destroyBlock, UM.updateNeighborsAt, UM.updateNeighbourShapes, UM.addAndRun, UM.runUpdates, UM.innerRun, UM.runNext, UM.updateNeighborsInFront, UM.checkIfExtend, UM.blockTick] <;> exact h _


theorem Sq_discard {α} {P : St → Prop} {m : M α} (h : Sq P m) : Sq P (discard m) := fun s hs => h s hs
theorem Sq_ctx {α} {P : St → Prop} {m : M α} (F : Prop) (hF : ∀ s, P s → F) (h : F → Sq P m) : Sq P m :=
  fun s hs => h (hF s hs) s hs
theorem CR_hasBE' {x y : BS} (h : CR x y) (hb : y.hasBE = true) : x = y := by
  rcases h with rfl | ⟨e1, c1⟩ | ⟨r1, rfl⟩
  · rfl
  · exfalso; cases y <;> simp [BS.hasBE, BS.btype] at hb c1 e1 <;> simp_all
  · simp [BS.hasBE] at hb
theorem CR_air {x : BS} (h : CR x .air) : RA x := by
  rcases h with rfl | ⟨e, c⟩ | ⟨r, -⟩
  · exact Or.inl rfl
  · exfalso; simp [BS.btype] at e c; rcases c with c | c | c <;> rw [c] at e <;> cases e
  · exact r
theorem CR_cls {x y : BS} (h : CR x y) (c : x.btype = .observer ∨ x.btype = .lamp ∨ x.btype = .noteBlock) :
    y.btype = x.btype := by
  rcases h with rfl | ⟨e, c'⟩ | ⟨r, rfl⟩
  · rfl
  · exact e.symm
  · exfalso; have := RA_btype r; rcases c with c | c | c <;> rcases this with h | h | h | h <;> rw [c] at h <;> cases h
theorem CR_of_btype {x y : BS} (e : x.btype = y.btype) (c : x.btype = .observer ∨ x.btype = .lamp ∨ x.btype = .noteBlock) :
    CR x y := Or.inr (Or.inl ⟨e, c⟩)
theorem Sq_false {α} {P : St → Prop} {m : M α} (h : ∀ s, ¬ P s) : Sq P m := fun s hs => absurd hs (h s)
theorem Sq_writeCell (site p old new) : Sq (fun s => CR (s.world p) new) (writeCell site p old new) := by
  intro s hs
  refine ⟨⟨rfl, fun q => rfl, fun q => ?_⟩, fun w => Or.inr rfl, fun q => Or.inl rfl⟩
  show CR (s.world q) (updFun s.world p new q)
  by_cases hq : q = p
  · subst hq; simpa [updFun] using hs
  · simp only [updFun, hq, if_false]; exact CR_refl _
theorem fittingBase_RA {st x : BS} (h : St.fittingBase st x = true) : RA x := by
  unfold St.fittingBase at h
  split at h
  · exact Or.inr (Or.inr ⟨_, _, rfl⟩)
  · simp at h

theorem Sq_playNote (st p) : Sq0 (playNote st p) := by
  unfold playNote
  refine Sq0_bind Sq0_get fun s => ?_
  split
  · split
    · exact Sq_blockEvent _
    · exact Sq_pure _ _
  · exact Sq_pure _ _

set_option hygiene false in
macro "sx0_one" : tactic => `(tactic| (first
  | assumption
  | with_reducible (refine Sq_discard ?_)
  | with_reducible (exact Sq_outOfFuel) | with_reducible (exact Sq_setOos _) | with_reducible (exact Sq_scheduleTick _ _ _) | with_reducible (exact Sq_blockEvent _) | with_reducible (exact Sq_getBE _) | with_reducible (exact Sq_beOf _)
  | with_reducible (exact ih.updateNeighborsAt _ _) | with_reducible (exact ih.updateNeighbourShapes _ _ _ _) | with_reducible (exact ih.addAndRun _) | with_reducible (exact ih.runUpdates)
  | with_reducible (exact ih.innerRun) | with_reducible (exact ih.runNext _) | with_reducible (exact ih.updateNeighborsInFront _ _) | with_reducible (exact ih.checkIfExtend _ _)
  | with_reducible (exact ih.affectRemoval _ _ _) | with_reducible (exact ih.blockTick _ _)
  | with_reducible (refine Sq0_get) | refine Sq0_getS _
  | with_reducible (refine Sq0_modify fun s => Qx.of_same rfl rfl rfl rfl)
  | with_reducible (refine Sq0_pure _)
  | with_reducible (refine Sq0_bind ?_ fun _ => ?_)
  | dsimp only
  | split
  | with_reducible (refine Sq0_forM _ _ fun _ => ?_)
  | (refine Sq_forIn _ _ fun _ _ => ?_)))

macro "sx0" : tactic => `(tactic| repeat sx0_one)

theorem SQ.succ {n} (ih : SQ n) : SQ (n+1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro site p st fl lim
    unfold UM.setBlock
    refine Sq_bind (ih.chunkSet _ _ _ _) fun x => Sq_true ?_
    split
    · exact Sq_pure _ _
    · sx0
  · intro site p st fl
    unfold UM.chunkSet
    refine Sq_getS p fun old => ?_
    refine Sq_ctx (CR old st) (fun s hs => hs.2 ▸ hs.1) fun hCR => ?_
    refine Sq_ite (Sq_pure _ _) ?_
    refine Sq_ctx (¬ (old == st) = true) (fun s hs => hs.2) fun hne => ?_
    have hne' : old ≠ st := fun h => hne (by simp [h])
    have hb : old.hasBE = false := by
      cases h : old.hasBE
      · rfl
      · exact absurd (CR_hasBE hCR h).symm hne'
    have hbs : st.hasBE = false := by
      cases h : st.hasBE
      · rfl
      · exact absurd (CR_hasBE' hCR h) hne'
    refine Sq_bind (Sq_writeCell _ _ _ _ |> Sq.mono (fun s hs => hs.1.1)) fun x => Sq_true ?_
    dsimp only
    simp only [hb, hbs, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hG : Sq0 (getS p >>= fun y => if (y.btype != st.btype) = true then pure none else
        if (!bit fl 512) = true then (UM.onPlace n st p old (bit fl 64) >>= fun _ => getS p >>= fun _ => pure (some old))
        else (getS p >>= fun _ => pure (some old))) := by
      refine Sq_true (Sq_getS p fun y => ?_)
      split
      · exact Sq_pure _ _
      · split
        · refine Sq_bind (Sq.mono ?_ (ih.onPlace st p old (bit fl 64))) fun _ => Sq_true ?_
          · rintro s ⟨-, hy⟩
            rename_i h _
            show (s.world p).btype = st.btype
            rw [hy]; simpa using h
          · sx0
        · refine Sq_true ?_; sx0
    split
    · exact Sq0_bind (ih.affectRemoval _ _ _) fun _ => hG
    · exact hG
  · intro st p old mv
    unfold UM.onPlace
    split
    · refine Sq_true ?_; sx0
    · refine Sq_get fun x => ?_
      split
      · dsimp only
        refine Sq_bind (Sq_discard (Sq.mono ?_ (ih.setBlock _ _ _ _ _))) fun _ => Sq_true ?_
        · intro s hs
          exact Or.inr (Or.inl ⟨hs.1, Or.inl (by rw [hs.1]; rfl)⟩)
        · sx0
      · exact Sq_true (Sq_pure _ _)
    · exact Sq_true (Sq_pure _ _)
  · intro st p mv
    unfold UM.affectRemoval
    split
    · sx0
    · dsimp only
      refine Sq_true (Sq_getS _ fun x => ?_)
      split
      · refine Sq_discard (Sq.mono ?_ (ih.destroyBlock _ _ _))
        rintro s ⟨-, hx⟩
        rename_i h
        rw [hx]; exact fittingBase_RA h
      · exact Sq_pure _ _
    · exact Sq_pure _ _
  · intro st p src mv
    unfold UM.neighborChanged
    refine Sq_get fun s0 => ?_
    split
    · exact Sq_true (by sx0)
    · exact Sq_true (by sx0)
    · dsimp only
      split
      · split
        · exact Sq_true (Sq_scheduleTick _ _ _)
        · refine Sq_discard (Sq.mono ?_ (ih.setBlock _ _ _ _ _))
          rintro s ⟨hs, -⟩
          rename_i lit _ _
          rw [hs]; exact CR_of_btype rfl (Or.inr (Or.inl rfl))
      · exact Sq_pure _ _
    · dsimp only
      split
      · split
        · refine Sq_bind (Sq_true (Sq_playNote _ _)) fun _ => ?_
          refine Sq_discard (Sq.mono ?_ (ih.setBlock _ _ _ _ _))
          rintro s1 ⟨s, ⟨hs, -⟩, hq⟩
          have := CR_cls (hq.1.2.2 p) (by rw [hs]; exact Or.inr (Or.inr rfl))
          exact CR_of_btype (by rw [this, hs]; rfl) (by rw [this, hs]; exact Or.inr (Or.inr rfl))
        · refine Sq_discard (Sq.mono ?_ (ih.setBlock _ _ _ _ _))
          rintro s ⟨hs, -⟩
          rw [hs]; exact CR_of_btype rfl (Or.inr (Or.inr rfl))
      · exact Sq_pure _ _
    · exact Sq_pure _ _
  · intro old new p fl lim
    unfold UM.updateOrDestroy
    split
    · split
      · refine Sq_discard (Sq.mono ?_ (ih.destroyBlock _ _ _))
        intro s hs
        rename_i h
        have : new = .air := by cases new <;> simp [BS.isAir] at h <;> rfl
        subst this; exact CR_air hs
      · exact Sq_discard (ih.setBlock _ _ _ _ _)
    · exact Sq_pure _ _
  · intro p d lim
    unfold UM.destroyBlock
    refine Sq_getS _ fun x => ?_
    split
    · exact Sq_pure _ _
    · exact Sq.mono (fun s hs => Or.inr (Or.inr ⟨hs.1, rfl⟩)) (ih.setBlock _ _ _ _ _)
  · intro p t; unfold UM.updateNeighborsAt; sx0
  · intro st p fl lim; unfold UM.updateNeighbourShapes; sx0
  · intro u; unfold UM.addAndRun; sx0
  · unfold UM.runUpdates; sx0
  · unfold UM.innerRun; sx0
  · intro u
    unfold UM.runNext
    split
    · refine Sq_true (Sq_getS _ fun y => ?_)
      refine Sq_bind (Sq.mono ?_ (ih.neighborChanged _ _ _ _)) fun _ => Sq_true (Sq_pure _ _)
      rintro s ⟨-, h⟩; exact h
    · exact Sq_pure _ _
    · refine Sq_true (Sq_getS _ fun y => ?_)
      refine Sq_bind (Sq.mono ?_ (ih.neighborChanged _ _ _ _)) fun _ => Sq_true (Sq_pure _ _)
      rintro s ⟨-, h⟩; exact h
    · refine Sq_true (Sq_getS _ fun cur => ?_)
      refine Sq_bind_K (fun x s s1 => CR cur x ∧ s1.world = s.world) ?_ ?_
      · intro s hs
        obtain ⟨h1, h2, h3, h4, h5⟩ := updateShape_spec cur _ _ _ _ s
        exact ⟨Qx.of_same h3 h4 h2 h5, h1, h2⟩
      · intro x
        refine Sq_bind (Sq.mono ?_ (ih.updateOrDestroy _ _ _ _ _)) fun _ => Sq_true (Sq_pure _ _)
        rintro s1 ⟨s, ⟨-, hc⟩, hq, hx, hw⟩
        show CR (s1.world _) x
        rw [hw, hc]; exact hx
  · intro p st; unfold UM.updateNeighborsInFront; sx0
  · intro p st; unfold UM.checkIfExtend
    refine Sq0_bind Sq0_get fun s => ?_
    split
    · rename_i _ sticky dir extended
      dsimp only
      generalize resolve s p dir true = r
      generalize s.get (p.rel dir 2) = g
      sx0
    · exact Sq_pure _ _
  · intro p t
    unfold UM.blockTick
    refine Sq_true (Sq_getS _ fun y => ?_)
    split
    · exact Sq_pure _ _
    · split
      · dsimp only
        have hmono : ∀ f' pw' b, Sq (fun s => True ∧ s.world p = BS.observer f' pw')
            (discard (UM.setBlock n Site.observerTick p (BS.observer f' b) 2 512)) := by
          intro f' pw' b
          refine Sq_discard (Sq.mono ?_ (ih.setBlock _ _ _ _ _))
          rintro s ⟨-, hs⟩
          rw [hs]; exact CR_of_btype rfl (Or.inl rfl)
        split
        · refine Sq_bind (hm := hmono _ _ _) fun _ => Sq_true ?_
          sx0
        · refine Sq_bind (hm := hmono _ _ _) fun _ => Sq_true ?_
          sx0
      · refine Sq_get fun s0 => ?_
        split
        · refine Sq_discard (Sq.mono ?_ (ih.setBlock _ _ _ _ _))
          rintro s ⟨⟨-, hs⟩, -⟩
          rw [hs]; exact CR_of_btype rfl (Or.inr (Or.inl rfl))
        · exact Sq_pure _ _
      · exact Sq_pure _ _

theorem SQ.all (n : Nat) : SQ n := by
  induction n with
  | zero => exact SQ.zero
  | succ n ih => exact SQ.succ ih

end UM.Speed.X
