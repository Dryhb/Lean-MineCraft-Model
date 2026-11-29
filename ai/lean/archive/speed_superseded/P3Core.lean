import UM.Speed.QuietX
import UM.Speed.Spec
namespace UM.Speed.X
open UM UM.Speed

theorem CR_from_moving {x y : BS} (h : CR x y) (hm : x.isMoving = true) : y = x := by
  rcases h with rfl | ⟨e, c⟩ | ⟨r, rfl⟩
  · rfl
  · exfalso; rw [isMoving_btype] at hm; rw [hm] at c; simp at c
  · exfalso; have := RA_btype r; rw [isMoving_btype] at hm; rw [hm] at this; simp at this

/-- The relation between the state `a` at the start of the block-entity phase and a state `b` during it. -/
structure Ph (a b : St) : Prop where
  size : b.bes.size = a.bes.size
  wr : ∀ w : Nat, b.wr[w]! = (none : Option Nat) ∨ b.wr[w]! = a.wr[w]!
  bm : ∀ p, b.beMap p = a.beMap p ∨ (b.beMap p = none ∧ ∀ id, a.beMap p = some id → (b.bes[id]!).removed = true)
  fld : ∀ id, id < a.bes.size → (b.bes[id]!).pos = (a.bes[id]!).pos ∧ (b.bes[id]!).moved = (a.bes[id]!).moved ∧
    (b.bes[id]!).extending = (a.bes[id]!).extending ∧ (b.bes[id]!).dir = (a.bes[id]!).dir ∧
    (b.bes[id]!).source = (a.bes[id]!).source ∧ (b.bes[id]!).hasLevel = (a.bes[id]!).hasLevel ∧
    (b.bes[id]!).progress ≤ (a.bes[id]!).progress + 1 ∧
    ((a.bes[id]!).removed = true → (b.bes[id]!).removed = true) ∧
    ((a.bes[id]!).removed = false → (b.bes[id]!).removed = true → 2 ≤ (a.bes[id]!).progress)
  c1 : ∀ p, (b.world p).isMoving = true → a.world p = b.world p
  c2 : ∀ p, (a.world p).isMoving = false → CR (a.world p) (b.world p)
  c3 : ∀ p, (a.world p).isMoving = true → b.world p = a.world p ∨
    ∃ id, a.beMap p = some id ∧ (a.bes[id]!).removed = false ∧ 2 ≤ (a.bes[id]!).progress ∧
      CR (a.bes[id]!).moved (b.world p) ∧ (b.world p).isMoving = false

theorem Ph.refl (a : St) : Ph a a :=
  ⟨rfl, fun _ => Or.inr rfl, fun _ => Or.inl rfl,
   fun id _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_add_right _ _, fun h => h, fun h h2 => by rw [h] at h2; cases h2⟩,
   fun _ _ => rfl, fun p h => CR_refl _, fun p h => Or.inl rfl⟩

theorem Ph.casc {a b c : St} (h : Ph a b) (hq : Qx b c) : Ph a c := by
  have hb : c.bes = b.bes := hq.1.1
  refine ⟨by rw [hb]; exact h.size, fun w => ?_, fun p => ?_, fun id hid => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rcases hq.2.1 w with h1 | h1
    · exact Or.inl h1
    · rcases h.wr w with h2 | h2
      · exact Or.inl (h1.trans h2)
      · exact Or.inr (h1.trans h2)
  · rcases hq.2.2 p with h1 | ⟨h1, h1'⟩
    · rcases h.bm p with h2 | ⟨h2, h2'⟩
      · exact Or.inl (h1.trans h2)
      · exact Or.inr ⟨h1.trans h2, by rw [hb]; exact h2'⟩
    · rcases h.bm p with h2 | ⟨h2, h2'⟩
      · refine Or.inr ⟨h1, fun id hid => ?_⟩
        have := h1' id (h2.trans hid)
        rw [hb]; exact this
      · exact Or.inr ⟨h1, by rw [hb]; exact h2'⟩
  · rw [hb]; exact h.fld id hid
  · have := Qs.moving hq.1 hp
    rw [← this] at hp; rw [← this]; exact h.c1 p hp
  · exact CR_trans (h.c2 p hp) (hq.1.2.2 p)
  · rcases h.c3 p hp with e | ⟨id, h1, h2, h3, h4, h5⟩
    · left
      have hm : (b.world p).isMoving = true := by rw [e]; exact hp
      rw [← e]; exact CR_from_moving (hq.1.2.2 p) hm
    · right
      refine ⟨id, h1, h2, h3, CR_trans h4 (hq.1.2.2 p), ?_⟩
      rw [← CR_isMoving (hq.1.2.2 p)]; exact h5

theorem getElem!_oob (s : Array BE) (id : Nat) (h : ¬ id < s.size) : s[id]! = default := by
  simp [getElem!_neg, h]

theorem Ph.fld' {a b : St} (h : Ph a b) (id : Nat) :
    (b.bes[id]!).moved = (a.bes[id]!).moved ∧ (b.bes[id]!).extending = (a.bes[id]!).extending ∧
    (b.bes[id]!).dir = (a.bes[id]!).dir ∧ (b.bes[id]!).source = (a.bes[id]!).source ∧
    (b.bes[id]!).progress ≤ (a.bes[id]!).progress + 1 ∧
    ((a.bes[id]!).removed = true → (b.bes[id]!).removed = true) ∧
    ((a.bes[id]!).removed = false → (b.bes[id]!).removed = true → 2 ≤ (a.bes[id]!).progress) := by
  by_cases hi : id < a.bes.size
  · obtain ⟨-, h2, h3, h4, h5, -, h7, h8, h9⟩ := h.fld id hi
    exact ⟨h2, h3, h4, h5, h7, h8, h9⟩
  · have e1 := getElem!_oob a.bes id hi
    have e2 := getElem!_oob b.bes id (by rw [h.size]; exact hi)
    rw [e1, e2]
    exact ⟨rfl, rfl, rfl, rfl, Nat.le_add_right _ _, fun h => h, fun h h2 => by rw [h] at h2; cases h2⟩

/-- live BE of b at p comes from a live BE of a at p with the same data and ≤ 1 more progress. -/
theorem Ph.beB1 {a b : St} (h : Ph a b) {p : Pos} {e' : BE} (he : b.beAt p = some e') :
    ∃ e, a.beAt p = some e ∧ e.moved = e'.moved ∧ e.extending = e'.extending ∧ e.dir = e'.dir ∧ e.source = e'.source ∧
      e'.progress ≤ e.progress + 1 := by
  unfold St.beAt at he
  cases hm : b.beMap p with
  | none => rw [hm] at he; simp at he
  | some id =>
    rw [hm] at he
    by_cases hr : b.bes[id]!.removed = true
    · simp [hr] at he
    · simp only [hr, ite_false] at he
      cases he
      have hbm := h.bm p
      rw [hm] at hbm
      rcases hbm with hbm | ⟨hbm, -⟩
      · obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := h.fld' id
        have hra : (a.bes[id]!).removed = false := by
          cases hh : (a.bes[id]!).removed
          · rfl
          · exact absurd (f6 hh) hr
        refine ⟨a.bes[id]!, ?_, f1.symm, f2.symm, f3.symm, f4.symm, f5⟩
        unfold St.beAt; rw [← hbm]; simp [hra]
      · cases hbm

theorem Ph.beB2 {a b : St} (h : Ph a b) {p : Pos} {e : BE} (he : a.beAt p = some e) :
    (∃ e', b.beAt p = some e') ∨ (b.beAt p = none ∧ 2 ≤ e.progress) := by
  unfold St.beAt at he
  cases hm : a.beMap p with
  | none => rw [hm] at he; simp at he
  | some id =>
    rw [hm] at he
    by_cases hr : a.bes[id]!.removed = true
    · simp [hr] at he
    · simp only [hr, ite_false] at he
      cases he
      have hra : (a.bes[id]!).removed = false := by simpa using hr
      obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := h.fld' id
      by_cases hbr : (b.bes[id]!).removed = true
      · right
        have hb : b.beAt p = none := by
          unfold St.beAt
          rcases h.bm p with h1 | ⟨h1, -⟩
          · rw [h1, hm]; simp [hbr]
          · rw [h1]
        exact ⟨hb, f7 hra hbr⟩
      · left
        rcases h.bm p with h1 | ⟨h1, h1'⟩
        · refine ⟨b.bes[id]!, ?_⟩
          unfold St.beAt; rw [h1, hm]; simp [hbr]
        · exact absurd (h1' id hm) hbr

theorem view_be (s : St) (p : Pos) : s.view.be p = (s.beAt p).map BE.v := rfl
theorem view_world (s : St) (p : Pos) : s.view.world p = s.world p := rfl

theorem wtail_nm (s : St) (q f) (hm : (s.world q).isMoving = false) : wtail s.view q f = 0 := by
  unfold wtail; rw [view_world]
  cases hw : s.world q <;> simp_all [BS.isMoving]

theorem wtail_m (s : St) (q f) (hm : (s.world q).isMoving = true) :
    wtail s.view q f = match s.beAt q with
      | some e => if e.extending && e.dir == f && !e.source && realBS e.moved then 3 - e.progress else 0
      | none => 0 := by
  unfold wtail; rw [view_world, view_be]
  cases hw : s.world q <;> simp_all [BS.isMoving]
  cases s.beAt q <;> simp [BE.v, rem]

theorem wtail_le {a b : St} (h : Ph a b) (q : Pos) (f : Dir) : wtail a.view q f ≤ wtail b.view q f + 1 := by
  by_cases hm : (b.world q).isMoving = true
  · have ha : (a.world q).isMoving = true := by rw [h.c1 q hm]; exact hm
    rw [wtail_m b q f hm, wtail_m a q f ha]
    cases hb : b.beAt q with
    | some e' =>
      obtain ⟨e, he, f1, f2, f3, f4, f5⟩ := h.beB1 hb
      rw [he]; simp only []
      rw [← f1, ← f2, ← f3, ← f4]
      split <;> omega
    | none =>
      cases hae : a.beAt q with
      | none => simp
      | some e =>
        rcases h.beB2 hae with ⟨e', he'⟩ | ⟨-, h2⟩
        · rw [hb] at he'; cases he'
        · simp only []; split <;> omega
  · have hm' : (b.world q).isMoving = false := by simpa using hm
    rw [wtail_nm b q f hm']
    by_cases ha : (a.world q).isMoving = true
    · rw [wtail_m a q f ha]
      rcases h.c3 q ha with e | ⟨id, h1, h2, h3, h4, h5⟩
      · exfalso; rw [e] at hm'; rw [ha] at hm'; cases hm'
      · have hae : a.beAt q = some (a.bes[id]!) := by
          unfold St.beAt; rw [h1]; simp [h2]
        rw [hae]; simp only []; split <;> omega
    · have ha' : (a.world q).isMoving = false := by simpa using ha
      rw [wtail_nm a q f ha']; omega

theorem real_m (s : St) (p) (hm : (s.world p).isMoving = true) :
    s.view.real p = match s.beAt p with | some e => realBS e.moved | none => false := by
  unfold View.real; rw [view_world, view_be]
  cases hw : s.world p <;> simp_all [BS.isMoving]
  cases s.beAt p <;> simp [BE.v]

theorem Ph.real {a b : St} (h : Ph a b) {p : Pos} (hr : b.view.real p = true) : a.view.real p = true := by
  by_cases hm : (b.world p).isMoving = true
  · have ha : (a.world p).isMoving = true := by rw [h.c1 p hm]; exact hm
    rw [real_m b p hm] at hr
    rw [real_m a p ha]
    cases hb : b.beAt p with
    | none => rw [hb] at hr; simp at hr
    | some e' =>
      rw [hb] at hr
      obtain ⟨e, he, f1, -⟩ := h.beB1 hb
      rw [he]; simp only [] at hr ⊢; rw [f1]; exact hr
  · have hm' : (b.world p).isMoving = false := by simpa using hm
    rw [real_nm _ _ hm'] at hr
    by_cases ha : (a.world p).isMoving = true
    · rcases h.c3 p ha with e | ⟨id, h1, h2, h3, h4, h5⟩
      · exfalso; rw [e] at hm'; rw [ha] at hm'; cases hm'
      · have hae : a.beAt p = some (a.bes[id]!) := by
          unfold St.beAt; rw [h1]; simp [h2]
        rw [real_m a p ha, hae]; exact CR_real h4 hr
    · have ha' : (a.world p).isMoving = false := by simpa using ha
      rw [real_nm _ _ ha']
      exact CR_real (h.c2 p ha') hr

theorem Ph.w {a b : St} (h : Ph a b) {p : Pos} (hr : b.view.real p = true) : a.view.w p ≤ b.view.w p + 1 := by
  by_cases hm : (b.world p).isMoving = true
  · have ha : (a.world p).isMoving = true := by rw [h.c1 p hm]; exact hm
    rw [real_m b p hm] at hr
    cases hb : b.beAt p with
    | none => rw [hb] at hr; simp at hr
    | some e' =>
      obtain ⟨e, he, f1, f2, f3, f4, f5⟩ := h.beB1 hb
      have wm : ∀ (s : St) (e : BE), (s.world p).isMoving = true → s.beAt p = some e → s.view.w p = 3 - e.progress := by
        intro s e hs hse
        unfold View.w; rw [view_world, view_be, hse]
        cases hw : s.world p <;> simp_all [BS.isMoving, BE.v, rem]
      rw [wm a e ha he, wm b e' hm hb]; omega
  · have hm' : (b.world p).isMoving = false := by simpa using hm
    rw [real_nm _ _ hm'] at hr
    by_cases ha : (a.world p).isMoving = true
    · rcases h.c3 p ha with e | ⟨id, h1, h2, h3, h4, h5⟩
      · exfalso; rw [e] at hm'; rw [ha] at hm'; cases hm'
      · have hae : a.beAt p = some (a.bes[id]!) := by
          unfold St.beAt; rw [h1]; simp [h2]
        have : a.view.w p = 3 - (a.bes[id]!).progress := by
          unfold View.w; rw [view_world, view_be, hae]
          cases hw : a.world p <;> simp_all [BS.isMoving, BE.v, rem]
        omega
    · have ha' : (a.world p).isMoving = false := by simpa using ha
      have hc := h.c2 p ha'
      rcases hc with e | ⟨e, c⟩ | ⟨r, e⟩
      · by_cases hp : ∃ s f, b.world p = .piston s f true
        · obtain ⟨s, f, hp⟩ := hp
          rw [w_piston a.view p s f (by simpa [St.view] using e.trans hp), w_piston b.view p s f (by simpa [St.view] using hp)]
          exact wtail_le h _ _
        · rw [w_other a.view p (by simpa [St.view] using ha') (fun s f hh => hp ⟨s, f, by simpa [St.view, e] using hh⟩)]
          omega
      · rw [w_class a.view p (by simpa [St.view] using c)]; omega
      · exfalso; have e' : b.view.world p = BS.air := e
        rw [e'] at hr; simp [realBS] at hr

theorem Ph.acct {a b : St} (h : Ph a b) : Acct 0 0 1 a b :=
  acct_of_pw 1 (fun _ hr => h.real hr) (fun _ hr => h.w hr)

theorem bindA' {α β} (m : M α) (f : α → M β) (s : St) :
    (m >>= f).run s = (f (m.run s).1).run (m.run s).2 := rfl
theorem getSA' {α} (p : Pos) (f : BS → M α) (s : St) : ((getS p >>= f : M α)).run s = (f (s.world p)).run s := rfl
theorem beSetA {α} (id : Nat) (g : BE → BE) (f : Unit → M α) (s : St) :
    ((beSet id g >>= f : M α)).run s = (f ()).run { s with bes := s.bes.modify id g } := rfl
theorem beOfA {α} (id : Nat) (f : BE → M α) (s : St) : ((beOf id >>= f : M α)).run s = (f (s.bes[id]!)).run s := rfl

theorem set_none (a : Array (Option Nat)) (i j : Nat) : (a.set! i none)[j]! = (none : Option Nat) ∨ (a.set! i none)[j]! = a[j]! := by
  show (a.setIfInBounds i none)[j]! = none ∨ (a.setIfInBounds i none)[j]! = a[j]!
  by_cases hi : i < a.size
  · by_cases hj : j < a.size
    · rw [getElem!_pos (a.setIfInBounds i none) j (by simpa using hj), getElem!_pos a j hj]
      by_cases hij : i = j
      · left; simp [Array.getElem_setIfInBounds, hij, hj]
      · right; simp [Array.getElem_setIfInBounds, hij, hj]
    · right
      rw [getElem!_neg (a.setIfInBounds i none) j (by simpa using hj), getElem!_neg a j hj]
  · right
    rw [Array.setIfInBounds_eq_of_size_le (by omega)]
theorem bes_modify_ne (a : Array BE) (i j : Nat) (f : BE → BE) (h : j ≠ i) : (a.modify i f)[j]! = a[j]! := by
  by_cases hj : j < a.size
  · rw [getElem!_pos (a.modify i f) j (by simpa using hj), getElem!_pos a j hj, Array.getElem_modify_of_ne (Ne.symm h)]
  · rw [getElem!_neg (a.modify i f) j (by simpa using hj), getElem!_neg a j hj]
theorem bes_modify_self (a : Array BE) (i : Nat) (f : BE → BE) (hi : i < a.size) : (a.modify i f)[i]! = f a[i]! := by
  rw [getElem!_pos (a.modify i f) i (by simpa using hi), getElem!_pos a i hi, Array.getElem_modify_self]

/-- updateFromNeighbourShapes: only schedules ticks; the result is a CR-successor of the input. -/
theorem foldl_shapes (p : Pos) : ∀ (l : List Dir) (acc : BS) (s : St),
    let r := (l.foldlM (fun acc d => do
        let np := p.rel d
        updateShape acc p d np (← getS np)) acc : M BS).run s
    CR acc r.1 ∧ r.2.world = s.world ∧ r.2.bes = s.bes ∧ r.2.beMap = s.beMap ∧ r.2.wr = s.wr := by
  intro l
  induction l with
  | nil => intro acc s; exact ⟨CR_refl _, rfl, rfl, rfl, rfl⟩
  | cons d l ih =>
    intro acc s
    simp only [List.foldlM_cons]
    show CR acc (((l.foldlM _ _ : M BS).run (((updateShape acc p d (p.rel d) (s.world (p.rel d))).run s).2)).1) ∧ _
    obtain ⟨h1, h2, h3, h4, h5⟩ := updateShape_spec acc p d (p.rel d) (s.world (p.rel d)) s
    obtain ⟨g1, g2, g3, g4, g5⟩ := ih ((updateShape acc p d (p.rel d) (s.world (p.rel d))).run s).1 ((updateShape acc p d (p.rel d) (s.world (p.rel d))).run s).2
    exact ⟨CR_trans h1 g1, g2.trans h2, g3.trans h3, g4.trans h4, g5.trans h5⟩

theorem ufns_spec (st : BS) (p : Pos) (s : St) :
    CR st ((updateFromNeighbourShapes st p).run s).1 ∧ ((updateFromNeighbourShapes st p).run s).2.world = s.world ∧
    ((updateFromNeighbourShapes st p).run s).2.bes = s.bes ∧ ((updateFromNeighbourShapes st p).run s).2.beMap = s.beMap ∧
    ((updateFromNeighbourShapes st p).run s).2.wr = s.wr := by
  unfold updateFromNeighbourShapes
  exact foldl_shapes p shapeOrder st s

theorem removeTicker_run (p : Pos) (s : St) : ((removeTicker p).run s).2 =
    match s.tickerAt p with
    | none => s
    | some w => { s with tickerAt := updFun s.tickerAt p none, wr := s.wr.set! w none } := rfl
theorem removeTicker_spec (p : Pos) (s : St) :
    ((removeTicker p).run s).2.world = s.world ∧ ((removeTicker p).run s).2.bes = s.bes ∧
    ((removeTicker p).run s).2.beMap = s.beMap ∧
    (∀ w : Nat, ((removeTicker p).run s).2.wr[w]! = (none : Option Nat) ∨ ((removeTicker p).run s).2.wr[w]! = s.wr[w]!) := by
  rw [removeTicker_run]
  cases h : s.tickerAt p with
  | none => exact ⟨rfl, rfl, rfl, fun w => Or.inr rfl⟩
  | some w0 =>
    refine ⟨rfl, rfl, rfl, fun w => ?_⟩
    exact set_none s.wr w0 w
theorem removeBE_some (p : Pos) (s : St) (id : Nat) (h : s.beMap p = some id) :
    ((removeBlockEntity p).run s).2.world = s.world ∧
    ((removeBlockEntity p).run s).2.bes = s.bes.modify id (fun b => { b with removed := true }) ∧
    (∀ q, ((removeBlockEntity p).run s).2.beMap q = updFun s.beMap p none q) ∧
    (∀ w : Nat, ((removeBlockEntity p).run s).2.wr[w]! = (none : Option Nat) ∨ ((removeBlockEntity p).run s).2.wr[w]! = s.wr[w]!) := by
  unfold removeBlockEntity
  simp only [UM.Speed.X.getA', h]
  show (((removeTicker p).run { { s with beMap := updFun s.beMap p none } with bes := s.bes.modify id (fun b => { b with removed := true }) }).2).world = s.world ∧ _
  obtain ⟨r1, r2, r3, r4⟩ := removeTicker_spec p { { s with beMap := updFun s.beMap p none } with bes := s.bes.modify id (fun b => { b with removed := true }) }
  refine ⟨r1, r2, fun q => ?_, fun w => ?_⟩
  · exact congrFun r3 q
  · rcases r4 w with h' | h'
    · exact Or.inl h'
    · exact Or.inr h'
theorem removeBE_none (p : Pos) (s : St) (h : s.beMap p = none) :
    ((removeBlockEntity p).run s).2.world = s.world ∧ ((removeBlockEntity p).run s).2.bes = s.bes ∧
    ((removeBlockEntity p).run s).2.beMap = s.beMap ∧
    (∀ w : Nat, ((removeBlockEntity p).run s).2.wr[w]! = (none : Option Nat) ∨ ((removeBlockEntity p).run s).2.wr[w]! = s.wr[w]!) := by
  unfold removeBlockEntity
  simp only [UM.Speed.X.getA', h]
  exact removeTicker_spec p s

end UM.Speed.X
