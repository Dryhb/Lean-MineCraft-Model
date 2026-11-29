import UM.Speed.Quiet
import UM.Speed.Spec
import UM.Speed.Frame

/-! ## (from P3Core) -/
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

/-! ## (from P3Land) -/
namespace UM.Speed.X
open UM UM.Speed

/-- the write step of a landing: cell p becomes st, nothing else (apart from tickers) changes -/
def Wst (p : Pos) (st : BS) (a b : St) : Prop :=
  b.world = updFun a.world p st ∧ b.bes = a.bes ∧ b.beMap = a.beMap ∧ b.wr = a.wr

def SqW {α} (p : Pos) (st : BS) (P : St → Prop) (m : M α) : Prop :=
  ∀ s, P s → ∃ s1, Wst p st s s1 ∧ Qx s1 (m.run s).2

theorem SqW_getS {α} {p st P} (q : Pos) {f : BS → M α}
    (hf : ∀ x, SqW p st (fun s => P s ∧ s.world q = x) (f x)) : SqW p st P (getS q >>= f) :=
  fun s hs => hf _ s ⟨hs, rfl⟩

theorem SqW_ctx {α} {p st P} {m : M α} (F : Prop) (hF : ∀ s, P s → F) (h : F → SqW p st P m) : SqW p st P m :=
  fun s hs => h (hF s hs) s hs

theorem SqW_ite_neg {α} {p st P} {c : Prop} [Decidable c] {m1 m2 : M α} (hc : ¬ c) (h : SqW p st P m2) :
    SqW p st P (if c then m1 else m2) := by
  intro s hs; simp only [hc, ite_false]; exact h s hs

theorem SqW_write {α} {p st P} (site : Site) (old : BS) {f : Unit → M α}
    (hf : Sq (fun s1 => ∃ s, P s ∧ Wst p st s s1) (f ())) : SqW p st P (writeCell site p old st >>= f) := by
  intro s hs
  have w : Wst p st s ((writeCell site p old st).run s).2 := ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨_, w, hf _ ⟨s, hs, w⟩⟩

abbrev SqN (p : Pos) {α} (m : M α) : Prop := Sq (fun s => s.beMap p = none) m

theorem beMap_none_stable {s s1 : St} {p : Pos} (h : s.beMap p = none) (hq : Qx s s1) : s1.beMap p = none := by
  rcases hq.2.2 p with e | ⟨e, -⟩
  · rw [e, h]
  · exact e

theorem SqN_bind {p} {α β} {m : M α} {f : α → M β} (hm : SqN p m) (hf : ∀ x, SqN p (f x)) : SqN p (m >>= f) :=
  Sq_bind hm fun x => Sq.mono (fun s1 ⟨s, hs, hq⟩ => beMap_none_stable hs hq) (hf x)

theorem SqN_of0 {p} {α} {m : M α} (h : Sq0 m) : SqN p m := Sq_true h

theorem SqN_removeBE (p : Pos) : SqN p (removeBlockEntity p) := by
  intro s hs
  obtain ⟨r1, r2, r3, r4⟩ := removeBE_none p s hs
  refine ⟨⟨r2, fun q => ?_, fun q => by rw [r1]; exact CR_refl _⟩, r4, fun q => Or.inl (by rw [r3])⟩
  simp [St.beAt, r2, r3]

theorem getBE_none_run (p : Pos) (s : St) (h : s.beMap p = none) : (getBE p).run s = (none, s) := by
  unfold getBE; simp only [UM.Speed.X.getA', h]; rfl

theorem SqN_getBE_none {p} {α} {f : Option Nat → M α} (h : SqN p (f none)) : SqN p (getBE p >>= f) := by
  intro s hs
  show Qx s ((f ((getBE p).run s).1).run ((getBE p).run s).2).2
  rw [getBE_none_run p s hs]
  exact h s hs

theorem chunkG {m : Nat} (ih : SQ m) (p : Pos) (st old : BS) (fl : Nat) :
    Sq0 (getS p >>= fun y => if (y.btype != st.btype) = true then pure none else
        if (!bit fl 512) = true then (UM.onPlace m st p old (bit fl 64) >>= fun _ => getS p >>= fun _ => pure (some old))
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

theorem hasBE_of_nm {st : BS} (h : st.isMoving = false) : st.hasBE = false := by
  cases st <;> simp_all [BS.isMoving, BS.hasBE]

theorem chunkSet_land (m : Nat) (site : Site) (p : Pos) (st : BS) (fl : Nat) (hst : st.isMoving = false) :
    SqW p st (fun s => (s.world p).isMoving = true ∧ s.beMap p = none) (chunkSet (m+1) site p st fl) := by
  have ih := SQ.all m
  have hbs := hasBE_of_nm hst
  unfold chunkSet
  refine SqW_getS p fun old => ?_
  refine SqW_ctx (old.isMoving = true) (fun s hs => hs.2 ▸ hs.1.1) fun hm => ?_
  have hne : ¬ (old == st) = true := by
    intro h
    have : old = st := by simpa using h
    rw [← this, hm] at hst; cases hst
  refine SqW_ite_neg hne ?_
  refine SqW_write _ _ ?_
  dsimp only
  refine Sq.mono (P' := fun s => s.beMap p = none) ?_ ?_
  · rintro s1 ⟨s, ⟨⟨-, hb⟩, -⟩, hw⟩
    rw [hw.2.2.1]; exact hb
  have hc : (old.btype != st.btype && old.hasBE) = true := by
    have o1 : old.btype = .moving := (isMoving_btype old).1 hm
    have o2 : old.hasBE = true := by cases old <;> simp_all [BS.isMoving, BS.hasBE]
    have s1 : st.btype ≠ .moving := fun h => by
      have := (isMoving_btype st).2 h; rw [hst] at this; cases this
    simp [o1, o2]
    exact fun h => s1 h.symm
  have hG := chunkG ih p st old fl
  have hT : Sq0 (if (old.btype != st.btype && (bit fl 1 || bit fl 64)) = true then
      (affectRemoval m old p (bit fl 64) >>= fun _ => getS p >>= fun y => if (y.btype != st.btype) = true then pure none else
        if (!bit fl 512) = true then (UM.onPlace m st p old (bit fl 64) >>= fun _ => getS p >>= fun _ => pure (some old))
        else (getS p >>= fun _ => pure (some old)))
      else (getS p >>= fun y => if (y.btype != st.btype) = true then pure none else
        if (!bit fl 512) = true then (UM.onPlace m st p old (bit fl 64) >>= fun _ => getS p >>= fun _ => pure (some old))
        else (getS p >>= fun _ => pure (some old)))) := by
    split
    · exact Sq0_bind (ih.affectRemoval _ _ _) fun _ => hG
    · exact hG
  simp only [hc, hbs, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split
  · refine SqN_getBE_none ?_
    dsimp only
    refine SqN_bind (SqN_removeBE p) fun _ => ?_
    exact SqN_of0 hT
  · refine SqN_bind (SqN_removeBE p) fun _ => ?_
    exact SqN_of0 hT

end UM.Speed.X

namespace UM.Speed.X

theorem SqW_bind0 {α β} {p st P} {m : M α} {f : α → M β} (hm : SqW p st P m) (hf : ∀ x, Sq0 (f x)) :
    SqW p st P (m >>= f) := by
  intro s hs
  obtain ⟨s1, hw, hq⟩ := hm s hs
  refine ⟨s1, hw, hq.trans ?_⟩
  exact hf _ _ trivial

theorem outOfFuel_oos {α} [Inhabited α] (s : St) : ((outOfFuel : M α).run s).2.oos.isSome = true := by
  unfold outOfFuel setOos
  show (if s.oos.isNone then { s with oos := some "fuel" } else s).oos.isSome = true
  split
  · rfl
  · rename_i h
    cases ho : s.oos with
    | none => rw [ho] at h; simp at h
    | some _ => rfl

theorem setBlock_land (n : Nat) (site : Site) (p : Pos) (st : BS) (fl : Nat) (lim : Int) (hst : st.isMoving = false)
    (s : St) (hs : (s.world p).isMoving = true ∧ s.beMap p = none) :
    ((setBlock n site p st fl lim).run s).2.oos.isSome = true ∨
    ∃ s1, Wst p st s s1 ∧ Qx s1 ((setBlock n site p st fl lim).run s).2 := by
  have ih := fun k => SQ.all k
  match n with
  | 0 =>
    left; unfold setBlock; exact outOfFuel_oos s
  | 1 =>
    left
    have h1 : ((chunkSet 0 site p st fl).run s).2.oos.isSome = true := by
      unfold chunkSet; exact outOfFuel_oos s
    have e : ((chunkSet 0 site p st fl).run s).1 = none := by
      unfold chunkSet outOfFuel; rfl
    unfold setBlock
    rw [UM.Speed.X.bindA', e]
    exact h1
  | k+2 =>
    right
    unfold setBlock
    refine SqW_bind0 (chunkSet_land k site p st fl hst) (fun x => ?_) s hs
    have ih := SQ.all (k+1)
    split
    · exact Sq_pure _ _
    · refine Sq0_bind (Sq0_getS _) fun y => ?_
      sx0

end UM.Speed.X

/-! ## (from P3Beta) -/
namespace UM.Speed.X
open UM UM.Speed

/-- Effect of one `beTick` on the BE `id`, seen from the state `b` before it. -/
structure TS (b c : St) (id : Nat) : Prop where
  size : c.bes.size = b.bes.size
  other : ∀ j : Nat, j ≠ id → c.bes[j]! = b.bes[j]!
  wr : ∀ w : Nat, c.wr[w]! = (none : Option Nat) ∨ c.wr[w]! = b.wr[w]!
  bm : ∀ q, c.beMap q = b.beMap q ∨ (c.beMap q = none ∧ ∀ j : Nat, b.beMap q = some j → (c.bes[j]!).removed = true)
  rm : ∀ j : Nat, (b.bes[j]!).removed = true → (c.bes[j]!).removed = true
  fl : (c.bes[id]!).pos = (b.bes[id]!).pos ∧ (c.bes[id]!).moved = (b.bes[id]!).moved ∧
    (c.bes[id]!).extending = (b.bes[id]!).extending ∧ (c.bes[id]!).dir = (b.bes[id]!).dir ∧
    (c.bes[id]!).source = (b.bes[id]!).source ∧ (c.bes[id]!).hasLevel = (b.bes[id]!).hasLevel
  t1 : (b.bes[id]!).progress < 2 → (c.bes[id]!).progress = (b.bes[id]!).progress + 1 ∧
    (c.bes[id]!).removed = (b.bes[id]!).removed ∧ c.world = b.world
  t2 : 2 ≤ (b.bes[id]!).progress → (c.bes[id]!).progress = (b.bes[id]!).progress ∧ (c.bes[id]!).removed = true ∧
    (∀ q, q ≠ (b.bes[id]!).pos → CR (b.world q) (c.world q)) ∧ CR (b.bes[id]!).moved (c.world (b.bes[id]!).pos) ∧
    (c.world (b.bes[id]!).pos).isMoving = false

theorem Ph.tick {a b c : St} {id : Nat} (h : Ph a b) (ts : TS b c id) (hid : id < a.bes.size)
    (hU : b.bes[id]! = a.bes[id]!) (hlive : (a.bes[id]!).removed = false)
    (hmap : a.beMap (a.bes[id]!).pos = some id) (hw : (b.world (a.bes[id]!).pos).isMoving = true) : Ph a c := by
  have hbid : b.bes[id]! = a.bes[id]! := hU
  refine ⟨by rw [ts.size]; exact h.size, fun w => ?_, fun q => ?_, fun j hj => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · rcases ts.wr w with h1 | h1
    · exact Or.inl h1
    · rcases h.wr w with h2 | h2
      · exact Or.inl (h1.trans h2)
      · exact Or.inr (h1.trans h2)
  · rcases ts.bm q with h1 | ⟨h1, h1'⟩
    · rcases h.bm q with h2 | ⟨h2, h2'⟩
      · exact Or.inl (h1.trans h2)
      · exact Or.inr ⟨h1.trans h2, fun j hj => ts.rm j (h2' j hj)⟩
    · rcases h.bm q with h2 | ⟨h2, h2'⟩
      · exact Or.inr ⟨h1, fun j hj => h1' j (h2.trans hj)⟩
      · exact Or.inr ⟨h1, fun j hj => ts.rm j (h2' j hj)⟩
  · by_cases hj' : j = id
    · subst hj'
      obtain ⟨f1, f2, f3, f4, f5, f6⟩ := ts.fl
      rw [hbid] at f1 f2 f3 f4 f5 f6
      refine ⟨f1, f2, f3, f4, f5, f6, ?_, ?_, ?_⟩
      · by_cases hp : (a.bes[j]!).progress < 2
        · have := (ts.t1 (by rw [hbid]; exact hp)).1
          rw [hbid] at this; omega
        · have := (ts.t2 (by rw [hbid]; omega)).1
          rw [hbid] at this; omega
      · intro hr; rw [hlive] at hr; cases hr
      · intro _ hcr
        by_cases hp : (a.bes[j]!).progress < 2
        · have := (ts.t1 (by rw [hbid]; exact hp)).2.1
          rw [hbid, hlive] at this; rw [this] at hcr; cases hcr
        · omega
    · obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := h.fld j hj
      rw [ts.other j hj']
      exact ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
  · -- c1
    by_cases hp : (a.bes[id]!).progress < 2
    · have := (ts.t1 (by rw [hbid]; exact hp)).2.2
      rw [this] at hq ⊢; exact h.c1 q hq
    · obtain ⟨-, -, hcell, hmv, hnm⟩ := ts.t2 (by rw [hbid]; omega)
      rw [hbid] at hcell hmv hnm
      by_cases hqp : q = (a.bes[id]!).pos
      · subst hqp; rw [hnm] at hq; cases hq
      · have := hcell q hqp
        have e := CR_moving this hq
        exact (h.c1 q (by rw [e]; exact hq)).trans e
  · -- c2
    by_cases hp : (a.bes[id]!).progress < 2
    · have := (ts.t1 (by rw [hbid]; exact hp)).2.2
      rw [this]; exact h.c2 q hq
    · obtain ⟨-, -, hcell, hmv, hnm⟩ := ts.t2 (by rw [hbid]; omega)
      rw [hbid] at hcell hmv hnm
      by_cases hqp : q = (a.bes[id]!).pos
      · subst hqp
        have := h.c1 _ hw
        rw [this] at hq; rw [hw] at hq; cases hq
      · exact CR_trans (h.c2 q hq) (hcell q hqp)
  · -- c3
    by_cases hp : (a.bes[id]!).progress < 2
    · have := (ts.t1 (by rw [hbid]; exact hp)).2.2
      rw [this]; exact h.c3 q hq
    · obtain ⟨-, hrm, hcell, hmv, hnm⟩ := ts.t2 (by rw [hbid]; omega)
      rw [hbid] at hcell hmv hnm
      by_cases hqp : q = (a.bes[id]!).pos
      · subst hqp
        right
        exact ⟨id, hmap, hlive, by omega, hmv, hnm⟩
      · have hq' := hcell q hqp
        rcases h.c3 q hq with e | ⟨id', h1, h2, h3, h4, h5⟩
        · left
          have hm : (b.world q).isMoving = true := by rw [e]; exact hq
          rw [← e]; exact CR_from_moving hq' hm
        · right
          refine ⟨id', h1, h2, h3, CR_trans h4 hq', ?_⟩
          rw [← CR_isMoving hq']; exact h5

/-- T2 intermediate state: BE `id` removed, everything else as in TS (no world information). -/
structure TB (b t : St) (id : Nat) : Prop where
  size : t.bes.size = b.bes.size
  other : ∀ j : Nat, j ≠ id → t.bes[j]! = b.bes[j]!
  wr : ∀ w : Nat, t.wr[w]! = (none : Option Nat) ∨ t.wr[w]! = b.wr[w]!
  bm : ∀ q, t.beMap q = b.beMap q ∨ (t.beMap q = none ∧ ∀ j : Nat, b.beMap q = some j → (t.bes[j]!).removed = true)
  fl : (t.bes[id]!).pos = (b.bes[id]!).pos ∧ (t.bes[id]!).moved = (b.bes[id]!).moved ∧
    (t.bes[id]!).extending = (b.bes[id]!).extending ∧ (t.bes[id]!).dir = (b.bes[id]!).dir ∧
    (t.bes[id]!).source = (b.bes[id]!).source ∧ (t.bes[id]!).hasLevel = (b.bes[id]!).hasLevel
  rmid : (t.bes[id]!).removed = true ∧ (t.bes[id]!).progress = (b.bes[id]!).progress

theorem TB.qx {b t u : St} {id : Nat} (h : TB b t id) (hq : Qx t u) : TB b u id := by
  have hb : u.bes = t.bes := hq.1.1
  refine ⟨by rw [hb]; exact h.size, fun j hj => by rw [hb]; exact h.other j hj, fun w => ?_, fun q => ?_,
    by rw [hb]; exact h.fl, by rw [hb]; exact h.rmid⟩
  · rcases hq.2.1 w with h1 | h1
    · exact Or.inl h1
    · rcases h.wr w with h2 | h2
      · exact Or.inl (h1.trans h2)
      · exact Or.inr (h1.trans h2)
  · rcases hq.2.2 q with h1 | ⟨h1, h1'⟩
    · rcases h.bm q with h2 | ⟨h2, h2'⟩
      · exact Or.inl (h1.trans h2)
      · exact Or.inr ⟨h1.trans h2, by rw [hb]; exact h2'⟩
    · rcases h.bm q with h2 | ⟨h2, h2'⟩
      · refine Or.inr ⟨h1, fun j hj => ?_⟩
        have := h1' j (h2.trans hj)
        rw [hb]; exact this
      · exact Or.inr ⟨h1, by rw [hb]; exact h2'⟩

theorem TB.wst {b t u : St} {id : Nat} {p : Pos} {st : BS} (h : TB b t id) (hw : Wst p st t u) : TB b u id := by
  obtain ⟨-, h2, h3, h4⟩ := hw
  refine ⟨by rw [h2]; exact h.size, fun j hj => by rw [h2]; exact h.other j hj, fun w => by rw [h4]; exact h.wr w,
    fun q => by rw [h3, h2]; exact h.bm q, by rw [h2]; exact h.fl, by rw [h2]; exact h.rmid⟩

theorem RA_of_CR {x y : BS} (hx : RA x) (h : CR x y) : RA y := by
  rcases h with rfl | ⟨e, c⟩ | ⟨-, rfl⟩
  · exact hx
  · exfalso; have := RA_btype hx; rcases c with c | c | c | c <;> rcases this with h | h | h | h <;> rw [c] at h <;> cases h
  · exact Or.inl rfl

theorem T2_finish {b T3 s4 S4 c : St} {id : Nat} {pos : Pos} {st moved : BS} (tb : TB b T3 id)
    (hw3 : T3.world = b.world) (hW : Wst pos st T3 s4) (hQ : Qx s4 S4) (hQ2 : Qx S4 c)
    (hcr : CR moved st) (hmv : moved.isMoving = false) (hpos : (b.bes[id]!).pos = pos)
    (hmoved : (b.bes[id]!).moved = moved) (hp : 2 ≤ (b.bes[id]!).progress) : TS b c id := by
  have t4 := (tb.wst hW).qx hQ |>.qx hQ2
  refine ⟨t4.size, t4.other, t4.wr, t4.bm, ?_, t4.fl, fun h => by omega, fun _ => ?_⟩
  · intro j hj
    by_cases hjj : j = id
    · subst hjj; exact t4.rmid.1
    · rw [t4.other j hjj]; exact hj
  · refine ⟨by rw [t4.rmid.2], t4.rmid.1, ?_, ?_, ?_⟩
    · intro q hq
      rw [hpos] at hq
      have h1 : s4.world q = b.world q := by rw [hW.1, hw3]; simp [updFun, hq]
      have := CR_trans (h1 ▸ CR_refl (s4.world q) : CR (b.world q) (s4.world q)) (hQ.1.2.2 q)
      exact CR_trans this (hQ2.1.2.2 q)
    · rw [hpos, hmoved]
      have h1 : s4.world pos = st := by rw [hW.1]; simp [updFun]
      have := hQ.1.2.2 pos
      rw [h1] at this
      exact CR_trans (CR_trans hcr this) (hQ2.1.2.2 pos)
    · rw [hpos]
      have h1 : s4.world pos = st := by rw [hW.1]; simp [updFun]
      have := hQ.1.2.2 pos
      rw [h1] at this
      have e1 := CR_isMoving hcr
      have e2 := CR_isMoving this
      have e3 := CR_isMoving (hQ2.1.2.2 pos)
      rw [← e3, ← e2, ← e1]; exact hmv

theorem frame_oos {a b : St} (h : Frame a b) (ha : a.oos.isSome = true) : b.oos.isSome = true := h.2.2 ha


theorem bindU (m : M Unit) (f : Unit → M α) (s : St) : (m >>= f).run s = (f ()).run (m.run s).2 := rfl

theorem discard_run {α} (m : M α) (s : St) : ((discard m).run s).2 = (m.run s).2 := rfl

theorem beSetS (id : Nat) (g : BE → BE) (s : St) : ((beSet id g).run s).2 = { s with bes := s.bes.modify id g } := rfl

theorem beTick_spec (k : Nat) (b : St) (id : Nat) (hid : id < b.bes.size) (hlive : (b.bes[id]!).removed = false)
    (hbm : b.beMap (b.bes[id]!).pos = some id) (hw : (b.world (b.bes[id]!).pos).isMoving = true)
    (hMv : ((b.bes[id]!).moved).isMoving = false)
    : TS b ((beTick (k+1) id).run b).2 id ∨ ((beTick (k+1) id).run b).2.oos.isSome = true := by
  unfold beTick
  rw [UM.Speed.X.getA']
  dsimp only
  rw [UM.Speed.X.beSetA, UM.Speed.X.beOfA]
  dsimp only
  rw [bes_modify_self _ _ _ hid]
  dsimp only
  by_cases hp : 2 ≤ (b.bes[id]!).progress
  · rw [if_pos hp]
    generalize hpos : (b.bes[id]!).pos = pos at hbm hw ⊢
    generalize hmoved : (b.bes[id]!).moved = moved at hMv ⊢
    have hsz : ∀ (f : BE → BE) (a : Array BE), (a.modify id f).size = a.size := fun f a => Array.size_modify
    have hid2 : id < (b.bes.modify id (fun x => { x with progressO := x.progress, lastTicked := b.gameTime })).size := by
      rw [hsz]; exact hid
    rw [bindU]
    generalize hS1 : ({ b with bes := b.bes.modify id (fun x => { x with progressO := x.progress, lastTicked := b.gameTime }) } : St) = S1
    have s1w : S1.world = b.world := by rw [← hS1]
    have s1m : S1.beMap = b.beMap := by rw [← hS1]
    have s1r : S1.wr = b.wr := by rw [← hS1]
    have s1b : S1.bes = b.bes.modify id (fun x => { x with progressO := x.progress, lastTicked := b.gameTime }) := by rw [← hS1]
    obtain ⟨r1, r2, r3, r4⟩ := removeBE_some pos S1 id (by rw [s1m]; exact hbm)
    generalize hT : ((removeBlockEntity pos).run S1).2 = T at r1 r2 r3 r4
    rw [beSetA, getSA']
    generalize hT2 : ({ T with bes := T.bes.modify id (fun x => { x with removed := true }) } : St) = T2
    have t2w : T2.world = b.world := by rw [← hT2]; exact r1.trans s1w
    have t2m : ∀ q, T2.beMap q = updFun b.beMap pos none q := by intro q; rw [← hT2]; exact (r3 q).trans (by rw [s1m])
    have t2r : ∀ w : Nat, T2.wr[w]! = (none : Option Nat) ∨ T2.wr[w]! = b.wr[w]! := by
      intro w; rw [← hT2]; rcases r4 w with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [h, s1r])
    have t2b : T2.bes = (((b.bes.modify id (fun x => { x with progressO := x.progress, lastTicked := b.gameTime })).modify id (fun x => { x with removed := true })).modify id (fun x => { x with removed := true })) := by
      rw [← hT2]; dsimp only; rw [r2, s1b]
    have t2sz : T2.bes.size = b.bes.size := by rw [t2b]; simp
    have t2o : ∀ j : Nat, j ≠ id → T2.bes[j]! = b.bes[j]! := by
      intro j hj; rw [t2b, bes_modify_ne _ _ _ _ hj, bes_modify_ne _ _ _ _ hj, bes_modify_ne _ _ _ _ hj]
    have t2id : T2.bes[id]! = { (b.bes[id]!) with progressO := (b.bes[id]!).progress, lastTicked := b.gameTime, removed := true } := by
      have h3 : id < ((b.bes.modify id (fun x => { x with progressO := x.progress, lastTicked := b.gameTime })).modify id (fun x => { x with removed := true })).size := by simpa using hid
      have h2 : id < (b.bes.modify id (fun x => { x with progressO := x.progress, lastTicked := b.gameTime })).size := by simpa using hid
      rw [t2b, bes_modify_self _ _ _ h3, bes_modify_self _ _ _ h2, bes_modify_self _ _ _ hid]
    obtain ⟨sg, fg, hmv⟩ : ∃ sg fg, b.world pos = BS.moving sg fg := by
      cases h : b.world pos <;> simp_all [BS.isMoving]
    rw [t2w, hmv]
    dsimp only
    rw [bindA']
    obtain ⟨u1, u2, u3, u4, u5⟩ := ufns_spec moved pos T2
    generalize hR : (updateFromNeighbourShapes moved pos).run T2 = R at u1 u2 u3 u4 u5
    obtain ⟨ns, T3⟩ := R
    dsimp only at u1 u2 u3 u4 u5 ⊢
    have hE := engP frameTickOK.toPrimOK k
    have tb3 : TB b T3 id := by
      have t2w' : T3.world = b.world := by rw [u2, t2w]
      refine ⟨by rw [u3, t2sz], fun j hj => by rw [u3, t2o j hj], fun w => ?_, fun q => ?_, ?_, ?_⟩
      · rw [u5]; exact t2r w
      · rw [u4, t2m q]
        by_cases hq : q = pos
        · subst hq
          right
          refine ⟨by simp [updFun], fun j hj => ?_⟩
          rw [hbm] at hj; cases hj
          rw [u3, t2id]
        · left; simp [updFun, hq]
      · rw [u3, t2id]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [u3, t2id]; exact ⟨rfl, rfl⟩
    have hw3 : T3.world = b.world := by rw [u2, t2w]
    have hP : (T3.world pos).isMoving = true ∧ T3.beMap pos = none := by
      refine ⟨by rw [hw3]; exact hw, ?_⟩
      rw [u4, t2m]; simp [updFun]
    have hcond : ns.isAir = true ∨ ¬ ns.isAir = true := by cases ns.isAir <;> simp
    rcases hcond with hair | hair
    · rw [if_pos hair, bindU, discard_run]
      rcases setBlock_land k Site.landingAir pos moved 340 512 hMv T3 hP with hl | ⟨s4, hW, hQ⟩
      · right
        exact frame_oos (hE.2.2.2.2.2.1 _ _ _ _ _ _) hl
      · have hnsair : ns = BS.air := by cases ns <;> simp_all [BS.isAir]
        subst hnsair
        have h1 : s4.world pos = moved := by rw [hW.1]; simp [updFun]
        have hcr2 : CR moved (((setBlock k Site.landingAir pos moved 340 512).run T3).2.world pos) := by
          have := hQ.1.2.2 pos; rw [h1] at this; exact this
        have hRA : RA (((setBlock k Site.landingAir pos moved 340 512).run T3).2.world pos) :=
          RA_of_CR (CR_air u1) hcr2
        have hQ2 := (SQ.all k).updateOrDestroy moved BS.air pos 3 512 _
          (Or.inr (Or.inr ⟨hRA, rfl⟩))
        left
        exact T2_finish tb3 hw3 hW hQ hQ2 (CR_refl moved) hMv hpos hmoved hp
    · rw [if_neg hair, bindU, discard_run]
      have hnm : ns.isMoving = false := by rw [← CR_isMoving u1]; exact hMv
      rcases setBlock_land k Site.landing pos ns 67 512 hnm T3 hP with hl | ⟨s4, hW, hQ⟩
      · right
        exact frame_oos (hE.2.2.2.2.2.2.2.2.2.1 _ _) hl
      · have hQ2 := (SQ.all k).addAndRun (Upd.simple pos ns.btype) ((setBlock k Site.landing pos ns 67 512).run T3).2 trivial
        left
        exact T2_finish tb3 hw3 hW hQ hQ2 u1 hMv hpos hmoved hp
  · rw [if_neg hp]
    have hsz : ∀ (f : BE → BE) (a : Array BE), (a.modify id f).size = a.size := fun f a => Array.size_modify
    have hid2 : id < (b.bes.modify id (fun x => { x with progressO := x.progress, lastTicked := b.gameTime })).size := by
      rw [hsz]; exact hid
    rw [beSetS]
    dsimp only
    left
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp
    · intro j hj
      rw [bes_modify_ne _ _ _ _ hj, bes_modify_ne _ _ _ _ hj]
    · intro w; exact Or.inr rfl
    · intro q; exact Or.inl rfl
    · intro j hj
      by_cases hjj : j = id
      · subst hjj
        rw [bes_modify_self _ _ _ hid2, bes_modify_self _ _ _ hid]
        simpa using hj
      · rw [bes_modify_ne _ _ _ _ hjj, bes_modify_ne _ _ _ _ hjj]; exact hj
    · rw [bes_modify_self _ _ _ hid2, bes_modify_self _ _ _ hid]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro hlt
      rw [bes_modify_self _ _ _ hid2, bes_modify_self _ _ _ hid]
      refine ⟨?_, rfl, rfl⟩
      dsimp only
      omega
    · intro h2; omega

end UM.Speed.X

/-! ## (from P3Loop) -/
namespace UM.Speed.X
open UM UM.Speed

/-- extra hypothesis (true in every reachable state): no block entity carries a moving piston as its block. -/
def MvOK (s : St) : Prop := ∀ id : Nat, id < s.bes.size → ((s.bes[id]!).moved).isMoving = false

/-- the facts about the phase's start state that the loop uses -/
structure AInv (a : St) (l : List Nat) : Prop where
  nodup : l.Nodup
  once : ∀ w₁ ∈ l, ∀ w₂ ∈ l, ∀ id : Nat, a.wr[w₁]! = some id → a.wr[w₂]! = some id →
    (a.bes[id]!).removed = false → w₁ = w₂
  lm : ∀ id : Nat, id < a.bes.size → (a.bes[id]!).removed = false → (a.bes[id]!).hasLevel = true →
    a.beMap (a.bes[id]!).pos = some id

/-- BEs not bound to an already processed wrapper are untouched -/
def U (a : St) (done : List Nat) (b : St) : Prop :=
  ∀ id : Nat, (∀ w ∈ done, a.wr[w]! ≠ some id) → b.bes[id]! = a.bes[id]!

def tbBody (n : Nat) (w : Nat) (kept : List Nat) : M (ForInStep (List Nat)) := do
  let s ← get
  match s.wr[w]! with
  | none => pure (ForInStep.yield kept)
  | some id =>
    if s.bes[id]!.removed = true then pure (ForInStep.yield kept)
    else do
      boundTick n id
      pure (ForInStep.yield (kept ++ [w]))

theorem tbBody_run (n w kept) (b : St) : (tbBody n w kept).run b =
    match b.wr[w]! with
    | none => (ForInStep.yield kept, b)
    | some id => if b.bes[id]!.removed = true then (ForInStep.yield kept, b)
      else (ForInStep.yield (kept ++ [w]), ((boundTick n id).run b).2) := by
  unfold tbBody
  rw [getA']
  cases h : b.wr[w]! with
  | none => rfl
  | some id =>
    simp only []
    by_cases hr : b.bes[id]!.removed = true
    · simp only [hr, ite_true]; rfl
    · simp only [hr, ite_false]; rfl

theorem boundTick_run (n id : Nat) (b : St) : ((boundTick n id).run b).2 =
    if (!(b.bes[id]!).removed && (b.bes[id]!).hasLevel) = true then
      (match b.get (b.bes[id]!).pos with
       | .moving .. => ((beTick n id).run b).2
       | _ => b)
    else b := by
  unfold boundTick
  rw [getA']
  dsimp only
  by_cases c : (!(b.bes[id]!).removed && (b.bes[id]!).hasLevel) = true
  · simp only [c, ite_true]
    cases hw : b.get (b.bes[id]!).pos <;> rfl
  · simp only [c, ite_false]; rfl

theorem step_tick (n : Nat) (a b : St) (l done rest : List Nat) (w : Nat) (id : Nat)
    (hl : l = done ++ w :: rest) (AI : AInv a l) (MV : MvOK a) (hPh : Ph a b) (hU : U a done b)
    (hwr : b.wr[w]! = some id) (hr : (b.bes[id]!).removed = false) :
    (Ph a ((boundTick n id).run b).2 ∧ U a (done ++ [w]) ((boundTick n id).run b).2) ∨
      ((boundTick n id).run b).2.oos.isSome = true := by
  have hUw : U a (done ++ [w]) b := fun j hj => hU j (fun w' hw' => hj w' (List.mem_append_left _ hw'))
  rw [boundTick_run]
  by_cases c : (!(b.bes[id]!).removed && (b.bes[id]!).hasLevel) = true
  · simp only [c, ite_true]
    have hlv : (b.bes[id]!).hasLevel = true := by simpa [hr] using c
    have hidb : id < b.bes.size := by
      by_cases hc : id < b.bes.size
      · exact hc
      · have := getElem!_oob b.bes id hc
        rw [this] at hlv; cases hlv
    have hida : id < a.bes.size := by rw [← hPh.size]; exact hidb
    cases hw : b.get (b.bes[id]!).pos with
    | moving sg fg =>
      simp only []
      -- the BE is untouched so far
      have hwa : a.wr[w]! = some id := by
        rcases hPh.wr w with h | h
        · rw [hwr] at h; cases h
        · rw [← h]; exact hwr
      have hra : (a.bes[id]!).removed = false := by
        cases h : (a.bes[id]!).removed
        · rfl
        · have := (hPh.fld id hida).2.2.2.2.2.2.2.1 h; rw [hr] at this; cases this
      have hUid : b.bes[id]! = a.bes[id]! := by
        apply hU
        intro w' hw' hwa'
        have hwl : w' ∈ l := by rw [hl]; exact List.mem_append_left _ hw'
        have hwl2 : w ∈ l := by rw [hl]; exact List.mem_append_right _ (List.mem_cons_self ..)
        have := AI.once w' hwl w hwl2 id hwa' hwa hra
        subst this
        have hnd := AI.nodup
        rw [hl] at hnd
        have := (List.nodup_append.1 hnd).2.2 w' hw' w' (List.mem_cons_self ..)
        exact this rfl
      have hlva : (a.bes[id]!).hasLevel = true := by
        have := (hPh.fld id hida).2.2.2.2.2.1; rw [← this]; exact hlv
      have hmap : a.beMap (a.bes[id]!).pos = some id := AI.lm id hida hra hlva
      have hposeq : (b.bes[id]!).pos = (a.bes[id]!).pos := by rw [hUid]
      have hMv : ((b.bes[id]!).moved).isMoving = false := by rw [hUid]; exact MV id hida
      have hbmap : b.beMap (b.bes[id]!).pos = some id := by
        rw [hposeq]
        rcases hPh.bm (a.bes[id]!).pos with h | ⟨-, h⟩
        · rw [h]; exact hmap
        · have := h id hmap
          rw [hUid, hra] at this; cases this
      have hwm : (b.world (b.bes[id]!).pos).isMoving = true := by
        have : b.world (b.bes[id]!).pos = BS.moving sg fg := hw
        rw [this]; rfl
      cases n with
      | zero =>
        right
        show (((beTick 0 id).run b).2).oos.isSome = true
        unfold beTick; exact outOfFuel_oos b
      | succ k =>
        rcases beTick_spec k b id hidb hr hbmap hwm hMv with ts | hos
        · left
          rw [hposeq] at hw
          refine ⟨hPh.tick ts hida hUid hra hmap (by rw [← hposeq]; exact hwm), ?_⟩
          intro j hj
          by_cases hjj : j = id
          · subst hjj; exact absurd hwa (hj w (List.mem_append_right _ (List.mem_singleton_self _)))
          · rw [ts.other j hjj]; exact hUw j (fun w' hw' => hj w' hw')
        · right; exact hos
    | _ => left; exact ⟨hPh, hUw⟩
  · simp only [c, ite_false]
    left; exact ⟨hPh, hUw⟩

theorem step_body (n : Nat) (a b : St) (l done rest : List Nat) (w : Nat) (kept : List Nat)
    (hl : l = done ++ w :: rest) (AI : AInv a l) (MV : MvOK a) (hPh : Ph a b) (hU : U a done b) :
    (Ph a ((tbBody n w kept).run b).2 ∧ U a (done ++ [w]) ((tbBody n w kept).run b).2) ∨
      ((tbBody n w kept).run b).2.oos.isSome = true := by
  have hUw : U a (done ++ [w]) b := fun j hj => hU j (fun w' hw' => hj w' (List.mem_append_left _ hw'))
  rw [tbBody_run]
  cases hwr : b.wr[w]! with
  | none => left; exact ⟨hPh, hUw⟩
  | some id =>
    simp only []
    by_cases hr : b.bes[id]!.removed = true
    · simp only [hr, ite_true]; left; exact ⟨hPh, hUw⟩
    · simp only [hr, ite_false]
      exact step_tick n a b l done rest w id hl AI MV hPh hU hwr (by simpa using hr)

theorem tbBody_yield (n w kept) (b : St) : ∃ k', ((tbBody n w kept).run b).1 = ForInStep.yield k' := by
  rw [tbBody_run]
  cases hwr : b.wr[w]! with
  | none => exact ⟨_, rfl⟩
  | some id =>
    simp only []
    by_cases hr : b.bes[id]!.removed = true
    · simp only [hr, ite_true]; exact ⟨_, rfl⟩
    · simp only [hr, ite_false]; exact ⟨_, rfl⟩

theorem pres_tbBody (n w kept) : Pres Frame (tbBody n w kept) := by
  have T := frameTickOK
  unfold tbBody
  refine pres_bind T.trans (pres_get T.refl) fun s => ?_
  split
  · exact pres_pure T.refl _
  · split
    · exact pres_pure T.refl _
    · exact pres_bind T.trans (pres_boundTick T n _) fun _ => pres_pure T.refl _

theorem frame_loop (n : Nat) (rest kept : List Nat) (b : St) :
    Frame b ((forIn rest kept (tbBody n)).run b).2 :=
  pres_forIn_list frameTickOK.refl frameTickOK.trans rest kept (fun w k => pres_tbBody n w k) b

theorem loop_ph (n : Nat) (a : St) (l : List Nat) (AI : AInv a l) (MV : MvOK a) :
    ∀ (rest done kept : List Nat) (b : St), l = done ++ rest → Ph a b → U a done b →
      Ph a ((forIn rest kept (tbBody n)).run b).2 ∨ ((forIn rest kept (tbBody n)).run b).2.oos.isSome = true := by
  intro rest
  induction rest with
  | nil => intro done kept b _ hPh _; left; exact hPh
  | cons w rest ih =>
    intro done kept b hl hPh hU
    rw [List.forIn_cons, bindA']
    obtain ⟨k', hk⟩ := tbBody_yield n w kept b
    rw [hk]
    dsimp only
    rcases step_body n a b l done rest w kept hl AI MV hPh hU with ⟨h1, h2⟩ | hos
    · exact ih (done ++ [w]) k' _ (by rw [hl]; simp) h1 h2
    · right
      exact frame_oos (frame_loop n rest k' _) hos

end UM.Speed.X

/-! ## (from P3) -/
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
