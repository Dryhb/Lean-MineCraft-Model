import UM.Speed.P3Land
import UM.Speed.Frame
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
  · exfalso; have := RA_btype hx; rcases c with c | c | c <;> rcases this with h | h | h | h <;> rw [c] at h <;> cases h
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
