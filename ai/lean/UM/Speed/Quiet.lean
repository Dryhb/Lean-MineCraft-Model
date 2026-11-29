import UM.Speed.Defs

/-! ## (from Quiet) -/
namespace UM.Speed
open UM

/-- Cell relation allowed in a cascade: unchanged, observer/lamp/note-block own state, head or extended base → air. -/
def RA (x : BS) : Prop := x = .air ∨ (∃ a b c, x = .head a b c) ∨ ∃ a b, x = .piston a b true

def CR (x y : BS) : Prop :=
  x = y ∨ (x.btype = y.btype ∧ (x.btype = .observer ∨ x.btype = .lamp ∨ x.btype = .noteBlock ∨ x.btype = .trapdoor)) ∨
  (RA x ∧ y = .air)

theorem CR_refl (x : BS) : CR x x := Or.inl rfl

theorem RA_btype {x : BS} (h : RA x) : x.btype = .air ∨ x.btype = .head ∨ x.btype = .piston ∨ x.btype = .stickyPiston := by
  rcases h with rfl | ⟨a, b, c, rfl⟩ | ⟨a, b, rfl⟩
  · simp [BS.btype]
  · simp [BS.btype]
  · cases a <;> simp [BS.btype]

theorem CR_trans {x y z : BS} (h1 : CR x y) (h2 : CR y z) : CR x z := by
  rcases h1 with rfl | ⟨e1, c1⟩ | ⟨r1, rfl⟩
  · exact h2
  · rcases h2 with rfl | ⟨e2, c2⟩ | ⟨r2, rfl⟩
    · exact Or.inr (Or.inl ⟨e1, c1⟩)
    · exact Or.inr (Or.inl ⟨e1.trans e2, c1⟩)
    · exfalso
      have := RA_btype r2
      rw [← e1] at this
      rcases c1 with h | h | h | h <;> rcases this with h' | h' | h' | h' <;> rw [h] at h' <;> cases h'
  · rcases h2 with h | ⟨e2, c2⟩ | ⟨r2, rfl⟩
    · subst h; exact Or.inr (Or.inr ⟨r1, rfl⟩)
    · exfalso
      rcases c2 with h | h | h <;> simp [BS.btype] at e2 h <;> rw [h] at e2 <;> cases e2
    · exact Or.inr (Or.inr ⟨r1, rfl⟩)

theorem CR_hasBE {x y : BS} (h : CR x y) (hb : x.hasBE = true) : y = x := by
  rcases h with rfl | ⟨e1, c1⟩ | ⟨r1, rfl⟩
  · rfl
  · exfalso; cases x <;> simp [BS.hasBE, BS.btype] at hb c1
  · exfalso; rcases r1 with rfl | ⟨a, b, c, rfl⟩ | ⟨a, b, rfl⟩ <;> simp [BS.hasBE] at hb

/-- Quiet step between two states: BE heap/live entries unchanged, each cell related by CR. -/
def Qs (a b : St) : Prop :=
  b.bes = a.bes ∧ (∀ p, b.beAt p = a.beAt p) ∧ ∀ p, CR (a.world p) (b.world p)

theorem Qs.refl (a : St) : Qs a a := ⟨rfl, fun _ => rfl, fun _ => CR_refl _⟩
theorem Qs.trans {a b c : St} (h1 : Qs a b) (h2 : Qs b c) : Qs a c :=
  ⟨h2.1.trans h1.1, fun p => (h2.2.1 p).trans (h1.2.1 p), fun p => CR_trans (h1.2.2 p) (h2.2.2 p)⟩
theorem Qs.of_same {a b : St} (h1 : b.bes = a.bes) (h2 : b.beMap = a.beMap) (h3 : b.world = a.world) : Qs a b := by
  refine ⟨h1, fun p => ?_, fun p => by rw [h3]; exact CR_refl _⟩
  simp [St.beAt, h1, h2]

/-! ## Hoare-style rules -/
def Sq {α} (P : St → Prop) (m : M α) : Prop := ∀ s, P s → Qs s (m.run s).2

theorem Sq.mono {α} {P P' : St → Prop} {m : M α} (h : ∀ s, P s → P' s) (hm : Sq P' m) : Sq P m :=
  fun s hs => hm s (h s hs)

theorem Sq_pure {α} (P) (x : α) : Sq P (pure x : M α) := fun s _ => Qs.refl s

theorem Sq_bind {α β} {P : St → Prop} {m : M α} {f : α → M β} (hm : Sq P m)
    (hf : ∀ x, Sq (fun s1 => ∃ s, P s ∧ Qs s s1) (f x)) : Sq P (m >>= f) := by
  intro s hs
  show Qs s ((f (m.run s).1).run (m.run s).2).2
  exact (hm s hs).trans (hf _ _ ⟨s, hs, hm s hs⟩)

theorem Sq_bind_K {α β} {P : St → Prop} {m : M α} {f : α → M β} (K : α → St → St → Prop)
    (hm : ∀ s, P s → Qs s (m.run s).2 ∧ K (m.run s).1 s (m.run s).2)
    (hf : ∀ x, Sq (fun s1 => ∃ s, P s ∧ Qs s s1 ∧ K x s s1) (f x)) : Sq P (m >>= f) := by
  intro s hs
  show Qs s ((f (m.run s).1).run (m.run s).2).2
  exact (hm s hs).1.trans (hf _ _ ⟨s, hs, (hm s hs).1, (hm s hs).2⟩)

theorem Sq_getS {α} {P : St → Prop} (p : Pos) {f : BS → M α}
    (hf : ∀ x, Sq (fun s => P s ∧ s.world p = x) (f x)) : Sq P (getS p >>= f) :=
  fun s hs => hf _ s ⟨hs, rfl⟩

theorem Sq_get {α} {P : St → Prop} {f : St → M α}
    (hf : ∀ x, Sq (fun s => P s ∧ s = x) (f x)) : Sq P (get >>= f) :=
  fun s hs => hf _ s ⟨hs, rfl⟩

theorem Sq_modify {P : St → Prop} {g : St → St} (h : ∀ s, P s → Qs s (g s)) : Sq P (modify g) :=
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
  show Qs s (if s.oos.isNone then { s with oos := some r } else s)
  split <;> exact Qs.of_same rfl rfl rfl

theorem Sq_outOfFuel {α} [Inhabited α] : Sq (fun _ => True) (outOfFuel : M α) := by
  unfold outOfFuel
  refine Sq_bind (Sq_setOos _) fun _ => Sq_true (Sq_pure _ _)

theorem Sq_scheduleTick (p t d) : Sq (fun _ => True) (scheduleTick p t d) :=
  fun s _ => Qs.of_same rfl rfl rfl

theorem Sq_blockEvent (e) : Sq (fun _ => True) (blockEvent e) :=
  fun s _ => Qs.of_same rfl rfl rfl

theorem Sq_getBE (p) : Sq (fun _ => True) (getBE p) := by
  unfold getBE
  refine Sq_get fun x => ?_
  intro s hs
  obtain ⟨-, rfl⟩ := hs
  cases h : s.beMap p with
  | none => simp only [h]; exact Qs.refl s
  | some id =>
    simp only [h]
    by_cases hr : s.bes[id]!.removed = true
    · simp only [hr, ite_true]
      change Qs s { s with beMap := updFun s.beMap p none }
      refine ⟨rfl, fun q => ?_, fun q => CR_refl _⟩
      by_cases hq : q = p
      · subst hq; simp [St.beAt, updFun, h, hr]
      · simp [St.beAt, updFun, hq]
    · simp only [hr, ite_false]; exact Qs.refl s

theorem Sq_beOf (id) : Sq (fun _ => True) (beOf id) := fun s _ => Qs.refl s


theorem getA' {α} (f : St → M α) (s : St) : StateT.run (get >>= f : M α) s = (f s).run s := rfl

theorem updateShape_spec (st : BS) (p : Pos) (d : Dir) (np : Pos) (ns : BS) (s : St) :
    CR st ((updateShape st p d np ns).run s).1 ∧ ((updateShape st p d np ns).run s).2.world = s.world ∧
      ((updateShape st p d np ns).run s).2.bes = s.bes ∧ ((updateShape st p d np ns).run s).2.beMap = s.beMap := by
  unfold updateShape
  cases st <;> first | exact ⟨CR_refl _, rfl, rfl, rfl⟩ | skip
  · rename_i f pw
    cases pw
    · by_cases h : (f == d && !s.hasTick p BType.observer) = true
      · simp only [getA', h, ite_true]; refine ⟨CR_refl _, ?_, ?_, ?_⟩ <;> rfl
      · simp only [getA', h]; refine ⟨CR_refl _, ?_, ?_, ?_⟩ <;> rfl
    · exact ⟨CR_refl _, rfl, rfl, rfl⟩
  · rename_i i k pw
    by_cases h : (d.axis == Axis.y) = true
    · simp only [getA', h, ite_true]; refine ⟨Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩), ?_, ?_, ?_⟩ <;> rfl
    · simp only [getA', h]; refine ⟨CR_refl _, ?_, ?_, ?_⟩ <;> rfl
  · rename_i a b c
    by_cases h : (d.opp == (BS.head a b c).facing && !s.headSurvives (BS.head a b c) p) = true
    · simp only [getA', h, ite_true]; refine ⟨Or.inr (Or.inr ⟨Or.inr (Or.inl ⟨a,b,c,rfl⟩), rfl⟩), ?_, ?_, ?_⟩ <;> rfl
    · simp only [getA', h]; refine ⟨CR_refl _, ?_, ?_, ?_⟩ <;> rfl

abbrev Sq0 {α} (m : M α) : Prop := Sq (fun _ => True) m

theorem Sq0_bind {α β} {m : M α} {f : α → M β} (hm : Sq0 m) (hf : ∀ x, Sq0 (f x)) : Sq0 (m >>= f) :=
  Sq_bind hm fun x => Sq_true (hf x)
theorem Sq0_pure {α} (x : α) : Sq0 (pure x : M α) := Sq_pure _ _
theorem Sq0_get : Sq0 (get : M St) := fun s _ => Qs.refl s
theorem Sq0_getS (p) : Sq0 (getS p) := fun s _ => Qs.refl s
theorem Sq0_modify {g : St → St} (h : ∀ s, Qs s (g s)) : Sq0 (modify g) := fun s _ => h s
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
  · exfalso; simp [BS.btype] at e c; rcases c with c | c | c | c <;> rw [c] at e <;> cases e
  · exact r
theorem CR_cls {x y : BS} (h : CR x y) (c : x.btype = .observer ∨ x.btype = .lamp ∨ x.btype = .noteBlock ∨ x.btype = .trapdoor) :
    y.btype = x.btype := by
  rcases h with rfl | ⟨e, c'⟩ | ⟨r, rfl⟩
  · rfl
  · exact e.symm
  · exfalso; have := RA_btype r; rcases c with c | c | c | c <;> rcases this with h | h | h | h <;> rw [c] at h <;> cases h
theorem CR_of_btype {x y : BS} (e : x.btype = y.btype) (c : x.btype = .observer ∨ x.btype = .lamp ∨ x.btype = .noteBlock ∨ x.btype = .trapdoor) :
    CR x y := Or.inr (Or.inl ⟨e, c⟩)
theorem Sq_false {α} {P : St → Prop} {m : M α} (h : ∀ s, ¬ P s) : Sq P m := fun s hs => absurd hs (h s)
theorem Sq_writeCell (site p old new) : Sq (fun s => CR (s.world p) new) (writeCell site p old new) := by
  intro s hs
  refine ⟨rfl, fun q => rfl, fun q => ?_⟩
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
macro "sq0_one" : tactic => `(tactic| (first
  | assumption
  | with_reducible (refine Sq_discard ?_)
  | with_reducible (exact Sq_outOfFuel) | with_reducible (exact Sq_setOos _) | with_reducible (exact Sq_scheduleTick _ _ _) | with_reducible (exact Sq_blockEvent _) | with_reducible (exact Sq_getBE _) | with_reducible (exact Sq_beOf _)
  | with_reducible (exact ih.updateNeighborsAt _ _) | with_reducible (exact ih.updateNeighbourShapes _ _ _ _) | with_reducible (exact ih.addAndRun _) | with_reducible (exact ih.runUpdates)
  | with_reducible (exact ih.innerRun) | with_reducible (exact ih.runNext _) | with_reducible (exact ih.updateNeighborsInFront _ _) | with_reducible (exact ih.checkIfExtend _ _)
  | with_reducible (exact ih.affectRemoval _ _ _) | with_reducible (exact ih.blockTick _ _)
  | with_reducible (refine Sq0_get) | refine Sq0_getS _
  | with_reducible (refine Sq0_modify fun s => Qs.of_same rfl rfl rfl)
  | with_reducible (refine Sq0_pure _)
  | with_reducible (refine Sq0_bind ?_ fun _ => ?_)
  | dsimp only
  | split
  | with_reducible (refine Sq0_forM _ _ fun _ => ?_)
  | (refine Sq_forIn _ _ fun _ _ => ?_)))

macro "sq0" : tactic => `(tactic| repeat sq0_one)

theorem SQ.succ {n} (ih : SQ n) : SQ (n+1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro site p st fl lim
    unfold UM.setBlock
    refine Sq_bind (ih.chunkSet _ _ _ _) fun x => Sq_true ?_
    split
    · exact Sq_pure _ _
    · sq0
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
          · sq0
        · refine Sq_true ?_; sq0
    split
    · exact Sq0_bind (ih.affectRemoval _ _ _) fun _ => hG
    · exact hG
  · intro st p old mv
    unfold UM.onPlace
    split
    · refine Sq_true ?_; sq0
    · refine Sq_get fun x => ?_
      split
      · dsimp only
        refine Sq_bind (Sq_discard (Sq.mono ?_ (ih.setBlock _ _ _ _ _))) fun _ => Sq_true ?_
        · intro s hs
          exact Or.inr (Or.inl ⟨hs.1, Or.inl (by rw [hs.1]; rfl)⟩)
        · sq0
      · exact Sq_true (Sq_pure _ _)
    · exact Sq_true (Sq_pure _ _)
  · intro st p mv
    unfold UM.affectRemoval
    split
    · sq0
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
    · exact Sq_true (by sq0)
    · exact Sq_true (by sq0)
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
          have := CR_cls (hq.2.2 p) (by rw [hs]; exact Or.inr (Or.inr (Or.inl rfl)))
          exact CR_of_btype (by rw [this, hs]; rfl) (by rw [this, hs]; exact Or.inr (Or.inr (Or.inl rfl)))
        · refine Sq_discard (Sq.mono ?_ (ih.setBlock _ _ _ _ _))
          rintro s ⟨hs, -⟩
          rw [hs]; exact CR_of_btype rfl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Sq_pure _ _
    · dsimp only
      split
      · refine Sq_discard (Sq.mono ?_ (ih.setBlock _ _ _ _ _))
        rintro s ⟨hs, -⟩
        rw [hs]; exact CR_of_btype rfl (Or.inr (Or.inr (Or.inr rfl)))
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
  · intro p t; unfold UM.updateNeighborsAt; sq0
  · intro st p fl lim; unfold UM.updateNeighbourShapes; sq0
  · intro u; unfold UM.addAndRun; sq0
  · unfold UM.runUpdates; sq0
  · unfold UM.innerRun; sq0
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
        obtain ⟨h1, h2, h3, h4⟩ := updateShape_spec cur _ _ _ _ s
        exact ⟨Qs.of_same h3 h4 h2, h1, h2⟩
      · intro x
        refine Sq_bind (Sq.mono ?_ (ih.updateOrDestroy _ _ _ _ _)) fun _ => Sq_true (Sq_pure _ _)
        rintro s1 ⟨s, ⟨-, hc⟩, hq, hx, hw⟩
        show CR (s1.world _) x
        rw [hw, hc]; exact hx
  · intro p st; unfold UM.updateNeighborsInFront; sq0
  · intro p st; unfold UM.checkIfExtend
    refine Sq0_bind Sq0_get fun s => ?_
    split
    · rename_i _ sticky dir extended
      dsimp only
      generalize resolve s p dir true = r
      generalize s.get (p.rel dir 2) = g
      sq0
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
          sq0
        · refine Sq_bind (hm := hmono _ _ _) fun _ => Sq_true ?_
          sq0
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

/-! ## Consequences: pointwise form and Acct 0 0 0 -/

theorem CR_moving {x y : BS} (h : CR x y) (hm : y.isMoving = true) : x = y := by
  rcases h with rfl | ⟨e, c⟩ | ⟨r, rfl⟩
  · rfl
  · exfalso; cases y <;> simp [BS.isMoving, BS.btype] at hm e c <;> simp_all
  · simp [BS.isMoving] at hm

theorem CR_real {x y : BS} (h : CR x y) (hr : realBS y = true) : realBS x = true := by
  rcases h with rfl | ⟨e, c⟩ | ⟨r, rfl⟩
  · exact hr
  · cases x <;> cases y <;> simp [realBS, BS.btype] at e c hr ⊢
  · simp [realBS] at hr

theorem class_cases (x : BS) (c : x.btype = .observer ∨ x.btype = .lamp ∨ x.btype = .noteBlock ∨ x.btype = .trapdoor) :
    (∃ f pw, x = .observer f pw) ∨ (∃ l, x = .lamp l) ∨ (∃ i k pw, x = .noteBlock i k pw) ∨
      ∃ f t o pw, x = .trapdoor f t o pw := by
  cases x with
  | piston s f e => cases s <;> simp [BS.btype] at c
  | observer f pw => exact Or.inl ⟨_, _, rfl⟩
  | lamp l => exact Or.inr (Or.inl ⟨_, rfl⟩)
  | noteBlock i k pw => exact Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl⟩))
  | trapdoor f t o pw => exact Or.inr (Or.inr (Or.inr ⟨_, _, _, _, rfl⟩))
  | _ => simp [BS.btype] at c

theorem w_class (V : View) (p : Pos) (c : (V.world p).btype = .observer ∨ (V.world p).btype = .lamp ∨ (V.world p).btype = .noteBlock ∨ (V.world p).btype = .trapdoor) :
    V.w p = 0 := by
  unfold View.w
  rcases class_cases _ c with ⟨f, pw, h⟩ | ⟨l, h⟩ | ⟨i, k, pw, h⟩ | ⟨f, t, o, pw, h⟩ <;> simp [h]

theorem Qs.moving {a b : St} (h : Qs a b) {p : Pos} (hm : (b.world p).isMoving = true) : a.world p = b.world p :=
  CR_moving (h.2.2 p) hm

theorem real_nm (V : View) (p : Pos) (hm : (V.world p).isMoving = false) : V.real p = realBS (V.world p) := by
  unfold View.real
  cases hw : V.world p <;> simp_all [BS.isMoving]

theorem isMoving_btype (x : BS) : x.isMoving = true ↔ x.btype = .moving := by
  cases x with
  | piston s f e => cases s <;> simp [BS.isMoving, BS.btype]
  | _ => simp [BS.isMoving, BS.btype]

theorem CR_isMoving {x y : BS} (h : CR x y) : x.isMoving = y.isMoving := by
  rcases h with rfl | ⟨e, c⟩ | ⟨r, rfl⟩
  · rfl
  · have h1 : x.isMoving = false := by
      cases h : x.isMoving
      · rfl
      · rw [isMoving_btype] at h; rw [h] at c; simp at c
    have h2 : y.isMoving = false := by
      cases h : y.isMoving
      · rfl
      · rw [isMoving_btype] at h; rw [e, h] at c; simp at c
    rw [h1, h2]
  · rcases r with rfl | ⟨a, b, c, rfl⟩ | ⟨a, b, rfl⟩ <;> rfl

theorem Qs.real {a b : St} (h : Qs a b) {p : Pos} (hr : b.view.real p = true) : a.view.real p = true := by
  have hmv := CR_isMoving (h.2.2 p)
  by_cases hm : (b.world p).isMoving = true
  · have := Qs.moving h hm
    unfold View.real at hr ⊢
    simp only [St.view] at hr ⊢
    rw [this, ← h.2.1 p]; exact hr
  · have hm' : (b.world p).isMoving = false := by simpa using hm
    have hm2 : (a.world p).isMoving = false := by rw [hmv]; exact hm'
    rw [real_nm _ _ hm2]
    rw [real_nm _ _ hm'] at hr
    exact CR_real (h.2.2 p) hr

def wtail (V : View) (q : Pos) (f : Dir) : Nat :=
  match V.world q, V.be q with
  | .moving .., some b => if b.extending && b.dir == f && !b.source && realBS b.moved then rem b else 0
  | _, _ => 0

theorem w_piston (V : View) (p : Pos) (s f) (hw : V.world p = .piston s f true) : V.w p = wtail V (p.rel f 2) f := by
  unfold View.w wtail; rw [hw]; rfl

theorem w_moving (V : View) (p : Pos) (s f) (hw : V.world p = .moving s f) : V.w p = (match V.be p with | some b => rem b | none => 0) := by
  unfold View.w; rw [hw]; rfl

theorem w_other (V : View) (p : Pos) (h1 : (V.world p).isMoving = false) (h2 : ∀ s f, V.world p ≠ .piston s f true) : V.w p = 0 := by
  unfold View.w
  cases hw : V.world p with
  | piston s f e => cases e; · rfl
                    · exact absurd hw (h2 s f)
  | moving s f => simp [hw, BS.isMoving] at h1
  | _ => rfl

theorem Qs.wtail_eq {a b : St} (h : Qs a b) (q : Pos) (f : Dir) : wtail a.view q f = wtail b.view q f := by
  by_cases hm : (b.world q).isMoving = true
  · have := Qs.moving h hm
    unfold wtail; simp only [St.view]; rw [this, h.2.1 q]
  · have hm' : (b.world q).isMoving = false := by simpa using hm
    have hm2 : (a.world q).isMoving = false := by rw [CR_isMoving (h.2.2 q)]; exact hm'
    unfold wtail; simp only [St.view]
    cases hb : b.world q <;> cases ha : a.world q <;> simp_all [BS.isMoving]

theorem Qs.w {a b : St} (h : Qs a b) {p : Pos} (hr : b.view.real p = true) : a.view.w p = b.view.w p := by
  have hc := h.2.2 p
  have hmv := CR_isMoving hc
  by_cases hm : (b.world p).isMoving = true
  · have hx := Qs.moving h hm
    cases hb : b.world p with
    | moving s f =>
      have e1 := w_moving a.view p s f (by simpa [St.view] using hx.trans hb)
      have e2 := w_moving b.view p s f (by simpa [St.view] using hb)
      rw [e1, e2]; simp only [St.view]; rw [h.2.1 p]
    | _ => simp [hb, BS.isMoving] at hm
  · have hm' : (b.world p).isMoving = false := by simpa using hm
    have hm2 : (a.world p).isMoving = false := by rw [hmv]; exact hm'
    rw [real_nm _ _ hm'] at hr
    rcases hc with e | ⟨e, c⟩ | ⟨r, e⟩
    · by_cases hp : ∃ s f, b.world p = .piston s f true
      · obtain ⟨s, f, hp⟩ := hp
        rw [w_piston a.view p s f (by simpa [St.view] using e.trans hp), w_piston b.view p s f (by simpa [St.view] using hp)]
        exact Qs.wtail_eq h _ _
      · rw [w_other a.view p (by simpa [St.view] using hm2) (fun s f hh => hp ⟨s, f, by simpa [St.view, e] using hh⟩),
            w_other b.view p (by simpa [St.view] using hm') (fun s f hh => hp ⟨s, f, by simpa [St.view] using hh⟩)]
    · rw [w_class a.view p (by simpa [St.view] using c), w_class b.view p (by simpa [St.view] using (e ▸ c))]
    · simp [St.view, e, realBS] at hr

theorem filter_sub_of_imp {α} (L : List α) (f g : α → Bool) (h : ∀ x ∈ L, f x = true → g x = true) :
    (L.filter f).Sublist (L.filter g) := by
  induction L with
  | nil => simp
  | cons x l ih =>
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases hf : f x = true
    · have hg := h x (List.mem_cons_self ..) hf
      simp [List.filter_cons, hf, hg, ih']
    · by_cases hg : g x = true
      · simp [List.filter_cons, hf, hg]; exact List.Sublist.cons _ ih'
      · simp [List.filter_cons, hf, hg, ih']

theorem sum_map_le {α} (l : List α) (f g : α → Nat) (K : Nat) (h : ∀ x ∈ l, f x ≤ g x + K) :
    (l.map f).sum ≤ (l.map g).sum + K * l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.mul_add, Nat.mul_one]; omega

/-- General pointwise criterion for `Acct 0 0 K`: real cells of b were real in a (same position), weights drop by ≤ K. -/
theorem acct_of_pw {a b : St} (K : Nat) (hr : ∀ p, b.view.real p = true → a.view.real p = true)
    (hw : ∀ p, b.view.real p = true → a.view.w p ≤ b.view.w p + K) : Acct 0 0 K a b := by
  intro u L _ _
  have hsub := filter_sub_of_imp L b.view.real a.view.real (fun x _ hx => hr x hx)
  have hle : cnt L b.view ≤ cnt L a.view := hsub.length_le
  refine ⟨hle, fun heq => ?_⟩
  have hl : (L.filter b.view.real) = (L.filter a.view.real) := hsub.eq_of_length heq
  have hmem : ∀ x ∈ L.filter b.view.real, b.view.real x = true := fun x hx => (List.mem_filter.1 hx).2
  refine ⟨?_, ?_⟩
  · have : phi L u b.view = phi L u a.view := by unfold phi; rw [hl]
    omega
  · have h1 : pot L a.view = ((L.filter b.view.real).map a.view.w).sum := by unfold pot; rw [hl]
    have h2 := sum_map_le (L.filter b.view.real) a.view.w b.view.w K (fun x hx => hw x (hmem x hx))
    have h3 : cnt L b.view = (L.filter b.view.real).length := rfl
    have h4 : cnt L a.view = cnt L b.view := heq.symm
    have h5 : pot L b.view = ((L.filter b.view.real).map b.view.w).sum := rfl
    rw [h1, h5, h4, h3]; omega

theorem Qs.acct {a b : St} (h : Qs a b) : Acct 0 0 0 a b :=
  acct_of_pw 0 (fun _ hr => h.real hr) (fun _ hr => by rw [h.w hr]; omega)

/-- Every cascade function run (the SQ API): `Sq P m` + precondition gives `Acct 0 0 0`. -/
theorem Sq.acct {α} {P : St → Prop} {m : M α} (h : Sq P m) {s : St} (hs : P s) : Acct 0 0 0 s (m.run s).2 :=
  (h s hs).acct

end UM.Speed

/-! ## (from QuietX) -/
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
    · simp only [getA', h, ite_true]; refine ⟨Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩), ?_, ?_, ?_, ?_⟩ <;> rfl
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
  · exfalso; simp [BS.btype] at e c; rcases c with c | c | c | c <;> rw [c] at e <;> cases e
  · exact r
theorem CR_cls {x y : BS} (h : CR x y) (c : x.btype = .observer ∨ x.btype = .lamp ∨ x.btype = .noteBlock ∨ x.btype = .trapdoor) :
    y.btype = x.btype := by
  rcases h with rfl | ⟨e, c'⟩ | ⟨r, rfl⟩
  · rfl
  · exact e.symm
  · exfalso; have := RA_btype r; rcases c with c | c | c | c <;> rcases this with h | h | h | h <;> rw [c] at h <;> cases h
theorem CR_of_btype {x y : BS} (e : x.btype = y.btype) (c : x.btype = .observer ∨ x.btype = .lamp ∨ x.btype = .noteBlock ∨ x.btype = .trapdoor) :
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
          have := CR_cls (hq.1.2.2 p) (by rw [hs]; exact Or.inr (Or.inr (Or.inl rfl)))
          exact CR_of_btype (by rw [this, hs]; rfl) (by rw [this, hs]; exact Or.inr (Or.inr (Or.inl rfl)))
        · refine Sq_discard (Sq.mono ?_ (ih.setBlock _ _ _ _ _))
          rintro s ⟨hs, -⟩
          rw [hs]; exact CR_of_btype rfl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Sq_pure _ _
    · dsimp only
      split
      · refine Sq_discard (Sq.mono ?_ (ih.setBlock _ _ _ _ _))
        rintro s ⟨hs, -⟩
        rw [hs]; exact CR_of_btype rfl (Or.inr (Or.inr (Or.inr rfl)))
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
