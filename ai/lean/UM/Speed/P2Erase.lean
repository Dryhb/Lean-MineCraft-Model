import UM.Speed.P2Split
import UM.Speed.Quiet
import UM.Speed.Frame
import UM.Speed.P2Shadow

/-! ## (from P2EraseA) -/
namespace UM.Speed.X
open UM UM.Speed

theorem chunkTail2_sqX (p : Pos) (st : BS) (old : BS) :
    Sq (fun s => st.hasBE = true → s.beAt p = none) (chunkTail2 p st old) := by
  unfold chunkTail2
  refine Sq_getS p fun z => ?_
  refine Sq_ite ?_ ?_
  · refine Sq_bind_K (fun x _ _ => x = none) (fun s hs => ⟨Sq_getBE p s trivial, ?_⟩) fun x => ?_
    · apply getBE_none; apply hs.1.1; exact (Bool.and_eq_true_iff.1 hs.2).1
    · intro s1 ⟨s, hs, hq, hx⟩
      subst hx
      exact Qx.refl s1
  · exact Sq_pure _ _

theorem chunkTailD_sqX (n : Nat) (ih : SQ n) (p : Pos) (st : BS) (fl : Nat) (old : BS) :
    Sq (fun s => st.hasBE = true → s.beAt p = none) (chunkTailD n p st fl old) := by
  unfold chunkTailD
  refine Sq_getS p fun y => ?_
  refine Sq_ite (Sq_pure _ _) ?_
  have hbt : Sq (fun s => (st.hasBE = true → s.beAt p = none) ∧ s.world p = y ∧ ¬ (y.btype != st.btype) = true)
      (if (!bit fl 512) = true then do
        onPlace n st p old (bit fl 64)
        chunkTail2 p st old
      else chunkTail2 p st old) := by
    refine Sq_ite ?_ ?_
    · refine Sq_bind (Sq.mono ?_ (ih.onPlace st p old (bit fl 64))) fun _ => ?_
      · rintro s ⟨⟨_, h2, h3⟩, _⟩
        rw [h2]; simpa using h3
      · refine Sq.mono ?_ (chunkTail2_sqX p st old)
        rintro s1 ⟨s, ⟨⟨h1, _⟩, _⟩, hq⟩ hy
        rw [hq.1.2.1 p]; exact h1 hy
    · refine Sq.mono ?_ (chunkTail2_sqX p st old)
      intro s hs; exact hs.1.1
  refine Sq.mono ?_ hbt
  intro s hs
  exact ⟨hs.1.1, hs.1.2, hs.2⟩

theorem chunkSet_specX (n : Nat) (site : Site) (p : Pos) (st : BS) (fl : Nat) (t : St)
    (hb : (t.world p).hasBE = false) (hbe : st.hasBE = true → t.beAt p = none) :
    Qx (wr t p st) ((chunkSet (n+1) site p st fl).run t).2 := by
  have ih := SQ.all n
  rw [chunkSet_eqD]
  have e0 : ∀ (f : BS → M (Option BS)), ((getS p >>= f).run t) = (f (t.world p)).run t := fun f => rfl
  rw [e0]
  by_cases h : (t.world p == st) = true
  · have h' : t.world p = st := by simpa using h
    rw [if_pos h]
    refine Qx.of_same rfl rfl ?_ rfl
    show t.world = updFun t.world p st
    funext q; by_cases hq : q = p
    · subst hq; simp [updFun, h']
    · simp [updFun, hq]
  · rw [if_neg h]
    show Qx (wr t p st) ((chunkRest n site p st fl (t.world p)
      ).run { t with world := updFun t.world p st, log := .write p (t.world p) st site :: t.log }).2
    rw [chunkRest_eq n site p st fl _ hb]
    have hT : Sq (fun s => st.hasBE = true → s.beAt p = none) (chunkTailD n p st fl (t.world p)) :=
      chunkTailD_sqX n ih p st fl _
    have hs : Sq (fun s => st.hasBE = true → s.beAt p = none)
        (if (((t.world p).btype != st.btype) && (bit fl 1 || bit fl 64)) = true then
            (affectRemoval n (t.world p) p (bit fl 64) >>= fun _ => chunkTailD n p st fl (t.world p))
          else chunkTailD n p st fl (t.world p)) :=
      Sq_ite (Sq_bind (Sq_true (ih.affectRemoval _ _ _))
        (fun _ => Sq.mono (fun s1 ⟨s, hs, hq⟩ hy => by rw [hq.1.2.1 p]; exact hs.1 hy) hT))
        (Sq.mono (fun s hs => hs.1) hT)
    have := hs { t with world := updFun t.world p st, log := .write p (t.world p) st site :: t.log } (fun hy => hbe hy)
    exact (Qx.of_same (a := wr t p st) (b := { t with world := updFun t.world p st, log := .write p (t.world p) st site :: t.log }) rfl rfl rfl rfl).trans this

theorem setBlockRest_sqX (n : Nat) (ih : SQ n) (p : Pos) (st : BS) (flags : Nat) (limit : Int) (r : Option BS) :
    Sq (fun _ => True) (setBlockRest n p st flags limit r) := by
  unfold setBlockRest
  split
  · exact Sq_pure _ _
  · rename_i old
    refine Sq_true (Sq0_bind (Sq0_getS p) fun y => ?_)
    sq0

theorem setBlock_specX (n : Nat) (site : Site) (p : Pos) (st : BS) (fl : Nat) (lim : Int) (t : St)
    (hb : (t.world p).hasBE = false) (hbe : st.hasBE = true → t.beAt p = none) :
    ((setBlock n site p st fl lim).run t).2.oos.isSome = true ∨
      Qx (wr t p st) ((setBlock n site p st fl lim).run t).2 := by
  cases n with
  | zero =>
    left
    rw [setBlock.eq_1]
    exact outOfFuel_oos (α := Bool) t
  | succ n =>
  rw [setBlock_eq]
  cases n with
  | zero =>
    left
    rw [chunkSet.eq_1]
    show ((setBlockRest 0 p st fl lim none).run ((outOfFuel : M (Option BS)).run t).2).2.oos.isSome = true
    exact outOfFuel_oos (α := Option BS) t
  | succ m =>
    right
    have h1 := chunkSet_specX m site p st fl t hb hbe
    have h2 := setBlockRest_sqX (m+1) (SQ.all _) p st fl lim ((chunkSet (m+1) site p st fl).run t).1
      ((chunkSet (m+1) site p st fl).run t).2 trivial
    exact h1.trans h2

end UM.Speed.X

/-! ## (from P2EraseB) -/
namespace UM.Speed.X
open UM UM.Speed

theorem arr_get_modify (xs : Array BE) (j i : Nat) (f : BE → BE) :
    (xs.modify j f)[i]! = if j = i ∧ j < xs.size then f xs[i]! else xs[i]! := by
  rw [Array.getElem!_eq_getD, Array.getElem!_eq_getD]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases h : j = i
  · subst h
    by_cases hj : j < xs.size
    · simp [hj]
    · simp [hj]
  · simp [h]

theorem arr_get_push (xs : Array BE) (x : BE) (i : Nat) :
    (xs.push x)[i]! = if i < xs.size then xs[i]! else if i = xs.size then x else default := by
  rw [Array.getElem!_eq_getD, Array.getElem!_eq_getD]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  by_cases h : i < xs.size
  · have : i ≠ xs.size := by omega
    simp [h, this]
  · by_cases h2 : i = xs.size
    · simp [h2]
    · simp [h, h2]

theorem arr_get_oob (xs : Array BE) (i : Nat) (h : ¬ i < xs.size) : xs[i]! = default := by
  rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
  rfl

theorem removed_lt (xs : Array BE) (i : Nat) (h : xs[i]!.removed = true) : i < xs.size := by
  refine Classical.byContradiction fun hc => ?_
  rw [arr_get_oob xs i hc] at h
  exact absurd h (by decide)

theorem arr_modify_id (xs : Array BE) (j : Nat) (f : BE → BE) (h : f xs[j]! = xs[j]!) : xs.modify j f = xs := by
  apply Array.ext
  · simp
  · intro i h1 h2
    rw [Array.getElem_modify]
    by_cases hj : j = i
    · subst hj
      simp only [ite_true]
      have : xs[j]! = xs[j] := by simp [h2]
      rw [this] at h; exact h
    · simp [hj]

/-- Qs with the lazy-clean relation on the BE map (the real state may have dropped entries of removed BEs). -/
def QB (a b : St) : Prop :=
  b.bes = a.bes ∧ (∀ p, CR (a.world p) (b.world p)) ∧
  ∀ p, b.beMap p = a.beMap p ∨ (b.beMap p = none ∧ ∀ id, a.beMap p = some id → a.bes[id]!.removed = true)

theorem beAt_rel (I a : St) (hb : a.bes = I.bes)
    (h : ∀ p, a.beMap p = I.beMap p ∨ (a.beMap p = none ∧ ∀ id, I.beMap p = some id → I.bes[id]!.removed = true)) :
    ∀ p, a.beAt p = I.beAt p := by
  intro p
  rcases h p with h | ⟨h1, h2⟩
  · simp [St.beAt, h, hb]
  · unfold St.beAt
    rw [h1]
    cases hI : I.beMap p with
    | none => rfl
    | some id => simp [h2 id hI]

theorem QB.qs {a b : St} (h : QB a b) : Qs a b :=
  ⟨h.1, beAt_rel a b h.1 h.2.2, h.2.1⟩

theorem QB.of_Qx {a b : St} (h : Qx a b) : QB a b := ⟨h.1.1, h.1.2.2, h.2.2⟩

theorem QB.refl (a : St) : QB a a := ⟨rfl, fun _ => CR_refl _, fun _ => Or.inl rfl⟩

theorem QB.trans {a b c : St} (h1 : QB a b) (h2 : QB b c) : QB a c := by
  refine ⟨h2.1.trans h1.1, fun p => CR_trans (h1.2.1 p) (h2.2.1 p), fun p => ?_⟩
  rcases h2.2.2 p with h | ⟨h, h2'⟩
  · rcases h1.2.2 p with h' | ⟨h', h1'⟩
    · exact Or.inl (h.trans h')
    · exact Or.inr ⟨h.trans h', h1'⟩
  · rcases h1.2.2 p with h' | ⟨h', h1'⟩
    · refine Or.inr ⟨h, fun id hid => ?_⟩
      have := h2' id (h'.trans hid)
      rw [h1.1] at this; exact this
    · exact Or.inr ⟨h, h1'⟩

theorem QB.wrw {I a : St} (h : QB I a) (p : Pos) (st : BS) : QB (UM.Speed.wr I p st) (UM.Speed.wr a p st) := by
  refine ⟨h.1, fun q => ?_, h.2.2⟩
  show CR (updFun I.world p st q) (updFun a.world p st q)
  by_cases hq : q = p
  · subst hq; simp [updFun]; exact CR_refl _
  · simp only [updFun, hq, ite_false]; exact h.2.1 q



theorem updateTicker_fields (id : Nat) (s : St) :
    ((updateTicker id).run s).2.bes = s.bes ∧ ((updateTicker id).run s).2.beMap = s.beMap ∧
    ((updateTicker id).run s).2.world = s.world := by
  unfold updateTicker
  rw [getA']
  simp only []
  split
  · split
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  · refine ⟨?_, ?_, ?_⟩ <;> (cases h : s.tickerAt s.bes[id]!.pos <;> simp only [removeTicker, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.run, h] <;> rfl)


def sbeBes (s : St) (id : Nat) : Array BE :=
  let b1 := s.bes.modify id (fun b => { b with cached := s.world s.bes[id]!.pos, hasLevel := true, removed := false })
  match s.beMap s.bes[id]!.pos with
  | some j => if j != id then b1.modify j (fun b => { b with removed := true }) else b1
  | none => b1

theorem sbe_false (s : St) (id : Nat) (h : (s.world s.bes[id]!.pos).hasBE = false) :
    ((setBlockEntity id).run s).2.bes = s.bes ∧ ((setBlockEntity id).run s).2.beMap = s.beMap ∧
    ((setBlockEntity id).run s).2.world = s.world := by
  unfold setBlockEntity
  rw [getA']
  simp only [St.get, h, Bool.false_eq_true, ↓reduceIte]
  exact updateTicker_fields id s

theorem sbe_run (s : St) (id : Nat) (h : (s.world s.bes[id]!.pos).hasBE = true) :
    (setBlockEntity id).run s =
      (updateTicker id).run { s with bes := sbeBes s id, beMap := updFun s.beMap s.bes[id]!.pos (some id) } := by
  unfold setBlockEntity
  rw [getA']
  simp only [St.get, h, ↓reduceIte]
  unfold sbeBes
  cases hm : s.beMap s.bes[id]!.pos with
  | none => simp only [hm]; rfl
  | some j =>
    by_cases hj : (j != id) = true
    · simp only [hm, hj, ↓reduceIte]; rfl
    · simp only [hm, hj, ↓reduceIte]; rfl

theorem sbe_true (s : St) (id : Nat) (h : (s.world s.bes[id]!.pos).hasBE = true) :
    ((setBlockEntity id).run s).2.bes = sbeBes s id ∧
    ((setBlockEntity id).run s).2.beMap = updFun s.beMap s.bes[id]!.pos (some id) ∧
    ((setBlockEntity id).run s).2.world = s.world := by
  rw [sbe_run s id h]
  exact updateTicker_fields id _


theorem QB.nb {I a : St} (hQ : QB I a) (p : Pos) (c m : BS) (d : Dir) (e sr : Bool) :
    QB ((newBE p c m d e sr).run I).2 ((newBE p c m d e sr).run a).2 := by
  have h1 : ((newBE p c m d e sr).run I).2.bes = I.bes.push { pos := p, cached := c, moved := m, dir := d, extending := e, source := sr } := rfl
  have h2 : ((newBE p c m d e sr).run a).2.bes = a.bes.push { pos := p, cached := c, moved := m, dir := d, extending := e, source := sr } := rfl
  refine ⟨?_, hQ.2.1, fun q => ?_⟩
  · rw [h1, h2, hQ.1]
  · show _ = _ ∨ (_ = none ∧ ∀ id, I.beMap q = some id → _)
    rcases hQ.2.2 q with h | ⟨h, h'⟩
    · exact Or.inl h
    · refine Or.inr ⟨h, fun id hid => ?_⟩
      have := h' id hid
      show ((newBE p c m d e sr).run I).2.bes[id]!.removed = true
      rw [h1, arr_get_push, if_pos (removed_lt _ _ this)]
      exact this

theorem rem_modify (xs : Array BE) (id i : Nat) (F : BE → BE) (hne : id ≠ i) (h : xs[i]!.removed = true) :
    (xs.modify id F)[i]!.removed = true := by
  rw [arr_get_modify, if_neg (fun h => hne h.1)]; exact h

theorem rem_modify2 (xs : Array BE) (j i : Nat) (h : xs[i]!.removed = true) :
    (xs.modify j (fun b => { b with removed := true }))[i]!.removed = true := by
  rw [arr_get_modify]
  by_cases hj : j = i ∧ j < xs.size
  · rw [if_pos hj]
  · rw [if_neg hj]; exact h

theorem sbeBes_removed (I : St) (id i : Nat) (hid : I.bes[id]!.removed = false) (hi : I.bes[i]!.removed = true) :
    (sbeBes I id)[i]!.removed = true := by
  have hne : id ≠ i := fun h => by rw [h] at hid; rw [hid] at hi; exact absurd hi (by decide)
  unfold sbeBes
  cases hm : I.beMap I.bes[id]!.pos with
  | none => simp only []; exact rem_modify _ _ _ _ hne hi
  | some j =>
    simp only []
    split
    · exact rem_modify2 _ _ _ (rem_modify _ _ _ _ hne hi)
    · exact rem_modify _ _ _ _ hne hi


theorem hasBE_cr {x y : BS} (h : CR x y) : x.hasBE = y.hasBE := by
  cases hx : x.hasBE
  · cases hy : y.hasBE
    · rfl
    · have := CR_hasBE' h hy; rw [this] at hx; rw [hx] at hy; cases hy
  · have := CR_hasBE h hx; rw [this]; exact hx.symm

theorem QB.sbe {I a : St} (hQ : QB I a) (id : Nat) (hid : I.bes[id]!.removed = false) :
    QB ((setBlockEntity id).run I).2 ((setBlockEntity id).run a).2 := by
  have hpos : a.bes[id]!.pos = I.bes[id]!.pos := by rw [hQ.1]
  have hcr := hQ.2.1 I.bes[id]!.pos
  cases hb : (I.world I.bes[id]!.pos).hasBE with
  | false =>
    have hb' : (a.world a.bes[id]!.pos).hasBE = false := by rw [hpos, ← hasBE_cr hcr, hb]
    obtain ⟨i1, i2, i3⟩ := sbe_false I id hb
    obtain ⟨a1, a2, a3⟩ := sbe_false a id hb'
    refine ⟨?_, ?_, ?_⟩
    · rw [a1, i1]; exact hQ.1
    · intro q; rw [a3, i3]; exact hQ.2.1 q
    · intro q; rw [a2, i2, i1]; exact hQ.2.2 q
  | true =>
    have hb' : (a.world a.bes[id]!.pos).hasBE = true := by rw [hpos, ← hasBE_cr hcr, hb]
    have hwe : a.world I.bes[id]!.pos = I.world I.bes[id]!.pos := CR_hasBE hcr hb
    obtain ⟨i1, i2, i3⟩ := sbe_true I id hb
    obtain ⟨a1, a2, a3⟩ := sbe_true a id hb'
    have hbes : sbeBes a id = sbeBes I id := by
      have hr := hQ.2.2 I.bes[id]!.pos
      unfold sbeBes
      rw [hpos, hwe, hQ.1]
      rcases hr with h | ⟨h, h'⟩
      · rw [h]
      · rw [h]
        cases hm : I.beMap I.bes[id]!.pos with
        | none => rfl
        | some j =>
          have hj := h' j hm
          have hne : (j != id) = true := by
            simp only [bne_iff_ne, ne_eq]
            intro hh; rw [hh] at hj; rw [hid] at hj; exact absurd hj (by decide)
          simp only [hne, ↓reduceIte]
          symm
          apply arr_modify_id
          have : ((I.bes.modify id fun b => { b with cached := I.world I.bes[id]!.pos, hasLevel := true, removed := false })[j]!) = I.bes[j]! := by
            rw [arr_get_modify, if_neg]
            intro hh
            have : j = id := hh.1.symm
            simp [this] at hne
          rw [this]
          cases hbj : I.bes[j]!
          rename_i p c m d e s pr po l r hl
          rw [hbj] at hj
          simp at hj
          simp [hj]
    refine ⟨?_, ?_, ?_⟩
    · rw [a1, i1, hbes]
    · intro q; rw [a3, i3]; exact hQ.2.1 q
    · intro q
      rw [a2, i2, i1, hpos]
      by_cases hq : q = I.bes[id]!.pos
      · subst hq; left; simp [updFun]
      · rcases hQ.2.2 q with h | ⟨h, h'⟩
        · left; simp [updFun, hq, h]
        · right
          refine ⟨by simp [updFun, hq, h], fun i hi => ?_⟩
          simp only [updFun, hq, ↓reduceIte] at hi
          exact sbeBes_removed I id i hid (h' i hi)

end UM.Speed.X

/-! ## (from P2EraseC) -/
namespace UM.Speed.X
open UM UM.Speed

/-- the out-of-scope flag never gets cleared -/
def OR (a b : St) : Prop := a.oos.isSome = true → b.oos.isSome = true

theorem ORprim : PrimOK OR where
  refl := fun _ h => h
  trans := fun _ _ _ h1 h2 h => h2 (h1 h)
  setOos := fun r s => (frameTickOK.setOos r s).2.2
  writeCell := fun a b c d s => (frameTickOK.writeCell a b c d s).2.2
  scheduleTick := fun a b c s => (frameTickOK.scheduleTick a b c s).2.2
  blockEvent := fun a s => (frameTickOK.blockEvent a s).2.2
  beSet := fun a b s => (frameTickOK.beSet a b s).2.2
  newBE := fun a b c d e f s => (frameTickOK.newBE a b c d e f s).2.2
  setBlockEntity := fun a s => (frameTickOK.setBlockEntity a s).2.2
  removeBlockEntity := fun a s => (frameTickOK.removeBlockEntity a s).2.2
  updateTicker := fun a s => (frameTickOK.updateTicker a s).2.2
  removeTicker := fun a s => (frameTickOK.removeTicker a s).2.2
  getBE := fun a s => (frameTickOK.getBE a s).2.2
  upd := fun s a b c h => h

theorem engOR (n : Nat) : EngP OR n := engP ORprim n

/-- weak simulation: out of scope, or quietly below the ideal state `I`. -/
def Ok (I s : St) : Prop := s.oos.isSome = true ∨ QB I s

theorem Ok.step {α} {m : M α} (hm : Pres OR m) {I I' : St}
    (h : ∀ a, QB I a → (m.run a).2.oos.isSome = true ∨ QB I' (m.run a).2) :
    ∀ s, Ok I s → Ok I' (m.run s).2 := by
  intro s hs
  rcases hs with hs | hs
  · exact Or.inl (hm s hs)
  · exact h s hs

theorem Ok.cascade {α} {m : M α} (hm : Pres OR m) (hq : Sq (fun _ => True) m) {I : St} :
    ∀ s, Ok I s → Ok I (m.run s).2 :=
  Ok.step hm (fun a ha => Or.inr (ha.trans (QB.of_Qx (hq a trivial))))


/-- newBE followed by setBlockEntity (as in moveBlocks) -/
def nbSbe (dest : Pos) (cached moved : BS) (dir : Dir) (ext src : Bool) : M Unit := do
  let id ← newBE dest cached moved dir ext src
  setBlockEntity id

theorem nbSbe_om (dest cached moved dir ext src) : Pres OR (nbSbe dest cached moved dir ext src) :=
  pres_bind ORprim.trans (ORprim.newBE _ _ _ _ _ _) (fun _ => ORprim.setBlockEntity _)

theorem nbSbe_QB {I a : St} (hQ : QB I a) (dest cached moved dir ext src) :
    QB ((nbSbe dest cached moved dir ext src).run I).2 ((nbSbe dest cached moved dir ext src).run a).2 := by
  show QB ((setBlockEntity ((newBE dest cached moved dir ext src).run I).1).run ((newBE dest cached moved dir ext src).run I).2).2
    ((setBlockEntity ((newBE dest cached moved dir ext src).run a).1).run ((newBE dest cached moved dir ext src).run a).2).2
  have h1 : ((newBE dest cached moved dir ext src).run a).1 = ((newBE dest cached moved dir ext src).run I).1 := by
    show a.bes.size = I.bes.size
    rw [hQ.1]
  rw [h1]
  refine QB.sbe (QB.nb hQ _ _ _ _ _ _) _ ?_
  show ((I.bes.push { pos := dest, cached := cached, moved := moved, dir := dir, extending := ext, source := src })[I.bes.size]!).removed = false
  rw [arr_get_push, if_neg (by omega), if_pos rfl]

def pushReal (n : Nat) (site : Site) (dest : Pos) (cached moved : BS) (dir : Dir) (ext src : Bool) : M Unit := do
  discard (setBlock n site dest cached 324 512)
  let id ← newBE dest cached moved dir ext src
  setBlockEntity id

def pushIdeal (dest : Pos) (cached moved : BS) (dir : Dir) (ext src : Bool) : M Unit := do
  modify fun s => wr s dest cached
  let id ← newBE dest cached moved dir ext src
  setBlockEntity id

theorem pushReal_om (n site dest cached moved dir ext src) : Pres OR (pushReal n site dest cached moved dir ext src) :=
  pres_bind ORprim.trans (pres_discard ((engOR n).1 _ _ _ _ _)) (fun _ => nbSbe_om dest cached moved dir ext src)

theorem pushStep (n : Nat) (site : Site) (dest : Pos) (cached moved : BS) (dir : Dir) (ext src : Bool)
    {I a : St} (hQ : QB I a) (hw : (I.world dest).hasBE = false)
    (hb : I.beAt dest = none) :
    ((pushReal n site dest cached moved dir ext src).run a).2.oos.isSome = true ∨
      QB ((pushIdeal dest cached moved dir ext src).run I).2 ((pushReal n site dest cached moved dir ext src).run a).2 := by
  have hwa : (a.world dest).hasBE = false := by rw [← hasBE_cr (hQ.2.1 dest)]; exact hw
  have hba : a.beAt dest = none := by rw [hQ.qs.2.1 dest]; exact hb
  have hR : (pushReal n site dest cached moved dir ext src).run a =
      (nbSbe dest cached moved dir ext src).run ((discard (setBlock n site dest cached 324 512)).run a).2 := rfl
  have hI : (pushIdeal dest cached moved dir ext src).run I =
      (nbSbe dest cached moved dir ext src).run (wr I dest cached) := rfl
  rw [hR, hI]
  rcases setBlock_specX n site dest cached 324 512 a hwa (fun _ => hba) with h | h
  · left
    exact nbSbe_om _ _ _ _ _ _ _ h
  · right
    exact nbSbe_QB ((hQ.wrw dest cached).trans (QB.of_Qx h)) _ _ _ _ _ _


theorem beAt_none_iff (s : St) (q : Pos) :
    s.beAt q = none ↔ (s.beMap q = none ∨ ∃ j, s.beMap q = some j ∧ s.bes[j]!.removed = true) := by
  unfold St.beAt
  cases h : s.beMap q with
  | none => simp
  | some j =>
    by_cases hr : s.bes[j]!.removed = true
    · simp [hr]
    · simp [hr]

theorem nbSbe_world (dest cached moved dir ext src) (s : St) :
    ((nbSbe dest cached moved dir ext src).run s).2.world = s.world := by
  show ((setBlockEntity ((newBE dest cached moved dir ext src).run s).1).run ((newBE dest cached moved dir ext src).run s).2).2.world = s.world
  generalize hs : ((newBE dest cached moved dir ext src).run s : Nat × St) = r
  have hw : r.2.world = s.world := by rw [← hs]; rfl
  cases hb : (r.2.world r.2.bes[r.1]!.pos).hasBE
  · rw [(sbe_false r.2 r.1 hb).2.2, hw]
  · rw [(sbe_true r.2 r.1 hb).2.2, hw]

theorem nbSbe_beAt_none (dest cached moved dir ext src) (s : St) (q : Pos) (hq : q ≠ dest)
    (h : s.beAt q = none) : ((nbSbe dest cached moved dir ext src).run s).2.beAt q = none := by
  show ((setBlockEntity ((newBE dest cached moved dir ext src).run s).1).run ((newBE dest cached moved dir ext src).run s).2).2.beAt q = none
  have hs1 : ((newBE dest cached moved dir ext src).run s).1 = s.bes.size := rfl
  have hs2 : ((newBE dest cached moved dir ext src).run s).2.bes =
      s.bes.push { pos := dest, cached := cached, moved := moved, dir := dir, extending := ext, source := src } := rfl
  have hs3 : ((newBE dest cached moved dir ext src).run s).2.beMap = s.beMap := rfl
  have hs4 : ((newBE dest cached moved dir ext src).run s).2.world = s.world := rfl
  generalize hr : ((newBE dest cached moved dir ext src).run s : Nat × St) = r at hs1 hs2 hs3 hs4
  have hpos : r.2.bes[r.1]!.pos = dest := by rw [hs1, hs2, arr_get_push, if_neg (by omega), if_pos rfl]
  have hid : r.2.bes[r.1]!.removed = false := by rw [hs1, hs2, arr_get_push, if_neg (by omega), if_pos rfl]
  rw [beAt_none_iff] at h ⊢
  have hrem : ∀ j : Nat, s.bes[j]!.removed = true → r.2.bes[j]!.removed = true := by
    intro j hj
    rw [hs2, arr_get_push, if_pos (removed_lt _ _ hj)]; exact hj
  cases hb : (r.2.world r.2.bes[r.1]!.pos).hasBE
  · obtain ⟨_, e2, _⟩ := sbe_false r.2 r.1 hb
    rw [e2, hs3]
    rcases h with h | ⟨j, hj, hj'⟩
    · exact Or.inl h
    · refine Or.inr ⟨j, hj, ?_⟩
      have := (sbe_false r.2 r.1 hb).1
      rw [this]; exact hrem j hj'
  · obtain ⟨e1, e2, _⟩ := sbe_true r.2 r.1 hb
    rw [e2, hpos]
    simp only [updFun, hq, ↓reduceIte]
    rw [hs3]
    rcases h with h | ⟨j, hj, hj'⟩
    · exact Or.inl h
    · refine Or.inr ⟨j, hj, ?_⟩
      rw [e1]
      exact sbeBes_removed r.2 r.1 j hid (hrem j hj')

theorem pushIdeal_world (dest cached moved dir ext src) (I : St) :
    ((pushIdeal dest cached moved dir ext src).run I).2.world = updFun I.world dest cached := by
  show ((nbSbe dest cached moved dir ext src).run (wr I dest cached)).2.world = _
  rw [nbSbe_world]; rfl

theorem pushIdeal_beAt (dest cached moved dir ext src) (I : St) (q : Pos) (hq : q ≠ dest)
    (h : I.beAt q = none) : ((pushIdeal dest cached moved dir ext src).run I).2.beAt q = none := by
  show ((nbSbe dest cached moved dir ext src).run (wr I dest cached)).2.beAt q = none
  exact nbSbe_beAt_none _ _ _ _ _ _ _ _ hq h

end UM.Speed.X

/-! ## (from P2EraseD) -/
namespace UM.Speed.X
open UM UM.Speed

/-- real second loop of `moveBlocks` (the body, state = (toUpdate, removed)). -/
def realB2 (n : Nat) (dir pushDir : Dir) (ext : Bool) (x : Pos × BS) (st : List BS × List Pos) :
    M (ForInStep (List BS × List Pos)) :=
  match x with
  | (pos, shape) => do
    let bs ← getS pos
    let dest := pos.rel pushDir
    let removed := st.2 ++ [dest]
    let actual := BS.moving false dir
    discard (setBlock n Site.pushMoving dest actual 324 512)
    let id ← newBE dest actual shape dir ext false
    setBlockEntity id
    let toUpdate := st.1 ++ [bs]
    pure (ForInStep.yield (toUpdate, removed))

/-- shadow loop body of `mbCore` -/
def idealB2 (dir pushDir : Dir) (ext : Bool) (x : Pos × BS) (removed : List Pos) : M (ForInStep (List Pos)) :=
  match x with
  | (pos, shape) =>
    let dest := pos.rel pushDir
    let removed := removed ++ [dest]
    do
    modify fun s => wr s dest (BS.moving false dir)
    let id ← newBE dest (BS.moving false dir) shape dir ext false
    setBlockEntity id
    pure (ForInStep.yield removed)

theorem realB2_run (n dir pushDir ext) (pos : Pos) (shape : BS) (b : List BS × List Pos) (a : St) :
    (realB2 n dir pushDir ext (pos, shape) b).run a =
      (ForInStep.yield (b.1 ++ [a.world pos], b.2 ++ [pos.rel pushDir]),
        ((pushReal n .pushMoving (pos.rel pushDir) (BS.moving false dir) shape dir ext false).run a).2) := rfl

theorem idealB2_run (dir pushDir ext) (pos : Pos) (shape : BS) (rm : List Pos) (I : St) :
    (idealB2 dir pushDir ext (pos, shape) rm).run I =
      (ForInStep.yield (rm ++ [pos.rel pushDir]),
        ((pushIdeal (pos.rel pushDir) (BS.moving false dir) shape dir ext false).run I).2) := rfl

theorem loop2_sim (n : Nat) (dir pushDir : Dir) (ext : Bool) :
    ∀ (l : List (Pos × BS)) (b : List BS × List Pos) (I a : St),
    (l.map (fun x => x.1.rel pushDir)).Nodup →
    (∀ x ∈ l, (I.world (x.1.rel pushDir)).hasBE = false ∧ I.beAt (x.1.rel pushDir) = none) →
    Ok I a →
    Ok ((forIn l b.2 (idealB2 dir pushDir ext)).run I).2 ((forIn l b (realB2 n dir pushDir ext)).run a).2 ∧
    ((forIn l b (realB2 n dir pushDir ext)).run a).1.2 = ((forIn l b.2 (idealB2 dir pushDir ext)).run I).1 ∧
    ((forIn l b.2 (idealB2 dir pushDir ext)).run I).1 = b.2 ++ l.map (fun x => x.1.rel pushDir) ∧
    (∀ q, q ∉ l.map (fun x => x.1.rel pushDir) →
      ((forIn l b.2 (idealB2 dir pushDir ext)).run I).2.world q = I.world q ∧
      (I.beAt q = none → ((forIn l b.2 (idealB2 dir pushDir ext)).run I).2.beAt q = none)) := by
  intro l
  induction l with
  | nil =>
    intro b I a _ _ hok
    simp only [List.forIn_nil]
    exact ⟨hok, rfl, (List.append_nil _).symm, fun q _ => ⟨rfl, id⟩⟩
  | cons x l ih =>
    intro b I a hnd hc hok
    obtain ⟨pos, shape⟩ := x
    have hnd' : (l.map (fun x => x.1.rel pushDir)).Nodup ∧ pos.rel pushDir ∉ l.map (fun x => x.1.rel pushDir) := by
      simp only [List.map_cons, List.nodup_cons] at hnd
      exact ⟨hnd.2, hnd.1⟩
    have hR : (forIn ((pos, shape) :: l) b (realB2 n dir pushDir ext)).run a =
        (forIn l (b.1 ++ [a.world pos], b.2 ++ [pos.rel pushDir]) (realB2 n dir pushDir ext)).run
          ((pushReal n .pushMoving (pos.rel pushDir) (BS.moving false dir) shape dir ext false).run a).2 := by
      rw [List.forIn_cons, StateT.run_bind, realB2_run]; rfl
    have hI : (forIn ((pos, shape) :: l) b.2 (idealB2 dir pushDir ext)).run I =
        (forIn l (b.2 ++ [pos.rel pushDir]) (idealB2 dir pushDir ext)).run
          ((pushIdeal (pos.rel pushDir) (BS.moving false dir) shape dir ext false).run I).2 := by
      rw [List.forIn_cons, StateT.run_bind, idealB2_run]; rfl
    rw [hR, hI]
    obtain ⟨I', hI'⟩ : ∃ I', I' = ((pushIdeal (pos.rel pushDir) (BS.moving false dir) shape dir ext false).run I).2 := ⟨_, rfl⟩
    obtain ⟨a', ha'⟩ : ∃ a', a' = ((pushReal n .pushMoving (pos.rel pushDir) (BS.moving false dir) shape dir ext false).run a).2 := ⟨_, rfl⟩
    rw [← hI', ← ha']
    have hok' : Ok I' a' := by
      rcases hok with ho | hq
      · exact Or.inl (by rw [ha']; exact pushReal_om _ _ _ _ _ _ _ _ a ho)
      · have h0 := hc (pos, shape) (List.mem_cons_self ..)
        rcases pushStep n .pushMoving (pos.rel pushDir) (BS.moving false dir) shape dir ext false hq h0.1 h0.2 with h | h
        · exact Or.inl (by rw [ha']; exact h)
        · exact Or.inr (by rw [hI', ha']; exact h)
    have hw' : ∀ q, q ≠ (pos.rel pushDir) → I'.world q = I.world q := by
      intro q hq
      rw [hI', pushIdeal_world]; simp [updFun, hq]
    have hc' : ∀ y ∈ l, (I'.world (y.1.rel pushDir)).hasBE = false ∧ I'.beAt (y.1.rel pushDir) = none := by
      intro y hy
      have hne : y.1.rel pushDir ≠ (pos.rel pushDir) := fun h => hnd'.2 (h ▸ List.mem_map_of_mem hy)
      have h0 := hc y (List.mem_cons_of_mem _ hy)
      exact ⟨by rw [hw' _ hne]; exact h0.1, by rw [hI']; exact pushIdeal_beAt _ _ _ _ _ _ _ _ hne h0.2⟩
    obtain ⟨r1, r2, r3, r4⟩ := ih (b.1 ++ [a.world pos], b.2 ++ [(pos.rel pushDir)]) I' a' hnd'.1 hc' hok'
    refine ⟨r1, r2, ?_, ?_⟩
    · rw [r3]; simp
    · intro q hq
      simp only [List.map_cons, List.mem_cons, not_or] at hq
      obtain ⟨k1, k2⟩ := r4 q hq.2
      refine ⟨k1.trans (hw' q hq.1), fun h => k2 ?_⟩
      rw [hI']; exact pushIdeal_beAt _ _ _ _ _ _ _ _ hq.1 h

end UM.Speed.X

/-! ## (from P2EraseE) -/
namespace UM.Speed.X
open UM UM.Speed

/-- the part of `moveBlocks` after the arm→air step -/
def mbRest (n : Nat) (pistonPos : Pos) (dir : Dir) (sticky extending : Bool) : M Bool := do
    match resolve (← get) pistonPos dir extending with
    | none => setOos "resolver fuel"; return false
    | some (false, _) => return false
    | some (true, r) =>
      let armPos := pistonPos.rel dir
      let toPush := r.toPush
      let toDestroy := r.toDestroy
      let s0 ← get
      let shapes := toPush.map s0.get
      let entries := toPush.zip shapes
      let pushDir := if extending then dir else dir.opp
      let mut toUpdate : List BS := []
      let mut removed : List Pos := []
      for pos in toDestroy.reverse do
        let st ← getS pos
        discard <| setBlock n .destroyPopped pos .air 18 512
        toUpdate := toUpdate ++ [st]
      for (pos, shape) in entries.reverse do
        let bs ← getS pos
        let dest := pos.rel pushDir
        removed := removed ++ [dest]
        let actual := BS.moving false dir
        discard <| setBlock n .pushMoving dest actual 324 512
        let id ← newBE dest actual shape dir extending false
        setBlockEntity id
        toUpdate := toUpdate ++ [bs]
      if extending then
        let headSt := BS.head sticky dir false
        let mp := BS.moving sticky dir
        removed := removed ++ [armPos]
        discard <| setBlock n .headMoving armPos mp 324 512
        let id ← newBE armPos mp headSt dir true true
        setBlockEntity id
      match hmIterOrder entries removed with
      | none => setOos "hashmap treeify"; return false
      | some order =>
        for (pos, _) in order do
          discard <| setBlock n .vacate pos .air 82 512
        for (pos, _) in order do
          updateNeighbourShapes n .air pos 2 512
        let mut idx := 0
        for pos in toDestroy.reverse do
          let st := toUpdate.getD idx .air
          idx := idx + 1
          affectRemoval n st pos false
          updateNeighborsAt n pos st.btype
        for pos in toPush.reverse do
          updateNeighborsAt n pos (toUpdate.getD idx .air).btype
          idx := idx + 1
        if extending then updateNeighborsAt n armPos .head
        return true

theorem mb_run (n : Nat) (p : Pos) (dir : Dir) (sticky ext : Bool) (t : St) :
    (moveBlocks (n+1) p dir sticky ext).run t =
      (mbRest n p dir sticky ext).run
        (if ext then t else
          match t.world (p.rel dir) with
          | .head .. => ((setBlock n .armToAir (p.rel dir) .air 276 512).run t).2
          | _ => t) := by
  rw [moveBlocks.eq_2]
  cases ext
  · have e : ∀ {α} (f : BS → M α), ((getS (p.rel dir)) >>= f).run t = (f (t.world (p.rel dir))).run t := fun f => rfl
    simp only [Bool.not_false, ite_true, e]
    cases hh : t.world (p.rel dir) <;> simp only [hh] <;> rfl
  · rfl


theorem run_bind' {α β} (m : M α) (f : α → M β) (s : St) :
    (m >>= f).run s = (f (m.run s).1).run (m.run s).2 := rfl

/-- the pure cascade tail of `moveBlocks` (after the vacate loop) -/
def mbTail2 (n : Nat) (p : Pos) (dir : Dir) (extending : Bool) (toDestroy toPush : List Pos)
    (toUpdate : List BS) (order : List (Pos × BS)) : M Bool := do
  for (pos, _) in order do
    updateNeighbourShapes n .air pos 2 512
  let mut idx := 0
  for pos in toDestroy.reverse do
    let st := toUpdate.getD idx .air
    idx := idx + 1
    affectRemoval n st pos false
    updateNeighborsAt n pos st.btype
  for pos in toPush.reverse do
    updateNeighborsAt n pos (toUpdate.getD idx .air).btype
    idx := idx + 1
  if extending then updateNeighborsAt n (p.rel dir) .head
  return true

def vacR (n : Nat) (x : Pos × BS) (_u : PUnit) : M (ForInStep PUnit) :=
  match x with
  | (pos, _) => do
    discard <| setBlock n .vacate pos .air 82 512
    pure (ForInStep.yield PUnit.unit)

def vacI (x : Pos × BS) (_u : PUnit) : M (ForInStep PUnit) :=
  match x with
  | (pos, _) => do
    modify fun s => wr s pos .air
    pure (ForInStep.yield PUnit.unit)

def mbEnd (n : Nat) (p : Pos) (dir : Dir) (extending : Bool) (entries : List (Pos × BS)) (toPush toDestroy : List Pos)
    (toUpdate : List BS) (removed : List Pos) : M Bool :=
  match hmIterOrder entries removed with
  | none => do setOos "hashmap treeify"; return false
  | some order => do
    discard (forIn order PUnit.unit (vacR n))
    mbTail2 n p dir extending toDestroy toPush toUpdate order

def mbIdealEnd (entries : List (Pos × BS)) (removed : List Pos) : M Bool :=
  match hmIterOrder entries removed with
  | none => pure false
  | some order => do
    discard (forIn order PUnit.unit vacI)
    pure true

theorem mbTail2_val (n p dir ext toDestroy toPush toUpdate order) (s : St) :
    ((mbTail2 n p dir ext toDestroy toPush toUpdate order).run s).1 = true := by
  unfold mbTail2
  cases ext <;> rfl

theorem mbTail2_om (n p dir ext toDestroy toPush toUpdate order) :
    Pres OR (mbTail2 n p dir ext toDestroy toPush toUpdate order) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := engOR n
  unfold mbTail2
  repeat' pres_step ORprim

theorem mbTail2_sq (n p dir ext toDestroy toPush toUpdate order) :
    Sq (fun _ => True) (mbTail2 n p dir ext toDestroy toPush toUpdate order) := by
  have ih := SQ.all n
  unfold mbTail2
  sq0


theorem setOos_oos (r : String) (s : St) : ((setOos r).run s).2.oos.isSome = true := by
  unfold setOos
  show (if s.oos.isNone = true then ({ s with oos := some r } : St) else s).oos.isSome = true
  by_cases h : s.oos.isNone = true
  · simp [h]
  · simp only [h]; cases hh : s.oos <;> simp_all

theorem vacR_run (n : Nat) (pos : Pos) (shape : BS) (a : St) :
    (vacR n (pos, shape) PUnit.unit).run a =
      (ForInStep.yield PUnit.unit, ((setBlock n .vacate pos .air 82 512).run a).2) := rfl

theorem vacI_run (pos : Pos) (shape : BS) (I : St) :
    (vacI (pos, shape) PUnit.unit).run I = (ForInStep.yield PUnit.unit, wr I pos .air) := rfl

theorem vac_sim (n : Nat) : ∀ (l : List (Pos × BS)) (I a : St),
    (∀ x ∈ l, (I.world x.1).hasBE = false) → Ok I a →
    Ok ((forIn l PUnit.unit vacI).run I).2 ((forIn l PUnit.unit (vacR n)).run a).2 := by
  intro l
  induction l with
  | nil => intro I a _ hok; exact hok
  | cons x l ih =>
    intro I a hc hok
    obtain ⟨pos, shape⟩ := x
    have hR : (forIn ((pos, shape) :: l) PUnit.unit (vacR n)).run a =
        (forIn l PUnit.unit (vacR n)).run ((setBlock n .vacate pos .air 82 512).run a).2 := by
      rw [List.forIn_cons, StateT.run_bind, vacR_run]; rfl
    have hI : (forIn ((pos, shape) :: l) PUnit.unit vacI).run I =
        (forIn l PUnit.unit vacI).run (wr I pos .air) := by
      rw [List.forIn_cons, StateT.run_bind, vacI_run]; rfl
    rw [hR, hI]
    refine ih _ _ ?_ ?_
    · intro y hy
      show (updFun I.world pos .air (y.1)).hasBE = false
      by_cases h : y.1 = pos
      · simp [updFun, h, BS.hasBE]
      · simp only [updFun, h, ↓reduceIte]; exact hc y (List.mem_cons_of_mem _ hy)
    · rcases hok with ho | hq
      · exact Or.inl ((engOR n).1 _ _ _ _ _ a ho)
      · have hwa : (a.world pos).hasBE = false := by
          rw [← hasBE_cr (hq.2.1 pos)]; exact hc (pos, shape) (List.mem_cons_self ..)
        rcases setBlock_specX n .vacate pos .air 82 512 a hwa (fun h => by simp [BS.hasBE] at h) with h | h
        · exact Or.inl h
        · exact Or.inr ((hq.wrw pos .air).trans (QB.of_Qx h))

theorem mbEnd_spec (n : Nat) (p : Pos) (dir : Dir) (ext : Bool) (entries : List (Pos × BS)) (toPush toDestroy : List Pos)
    (toUpdate : List BS) (removed : List Pos) (I s : St)
    (hc : ∀ order, hmIterOrder entries removed = some order → ∀ x ∈ order, (I.world x.1).hasBE = false)
    (hok : Ok I s) :
    Ok ((mbIdealEnd entries removed).run I).2 ((mbEnd n p dir ext entries toPush toDestroy toUpdate removed).run s).2 ∧
    ((mbEnd n p dir ext entries toPush toDestroy toUpdate removed).run s).1 = ((mbIdealEnd entries removed).run I).1 ∧
    (((mbIdealEnd entries removed).run I).1 = false →
      ((mbEnd n p dir ext entries toPush toDestroy toUpdate removed).run s).2.oos.isSome = true) := by
  unfold mbEnd mbIdealEnd
  cases hh : hmIterOrder entries removed with
  | none =>
    simp only []
    refine ⟨Or.inl ?_, rfl, fun _ => ?_⟩ <;>
    · show ((setOos "hashmap treeify" >>= fun _ => pure false : M Bool).run s).2.oos.isSome = true
      exact setOos_oos _ s
  | some order =>
    simp only []
    have hv := vac_sim n order I s (hc order hh) hok
    refine ⟨?_, ?_, fun h => absurd h (by simp)⟩
    · exact Ok.cascade (mbTail2_om _ _ _ _ _ _ _ _) (mbTail2_sq _ _ _ _ _ _ _ _) _ hv
    · exact (mbTail2_val _ _ _ _ _ _ _ _ _).trans rfl


theorem mbRest_false (n : Nat) (p : Pos) (dir : Dir) (sticky : Bool) (t1 : St) (r : RSt)
    (hres : resolve t1 p dir false = some (true, r)) (hD : r.toDestroy = []) :
    (mbRest n p dir sticky false).run t1 =
      (mbEnd n p dir false (r.toPush.zip (r.toPush.map t1.get)) r.toPush [] 
        ((forIn (r.toPush.zip (r.toPush.map t1.get)).reverse (([] : List BS), ([] : List Pos)) (realB2 n dir dir.opp false)).run t1).1.1
        ((forIn (r.toPush.zip (r.toPush.map t1.get)).reverse (([] : List BS), ([] : List Pos)) (realB2 n dir dir.opp false)).run t1).1.2).run
      ((forIn (r.toPush.zip (r.toPush.map t1.get)).reverse (([] : List BS), ([] : List Pos)) (realB2 n dir dir.opp false)).run t1).2 := by
  unfold mbRest
  rw [run_bind']
  have e0 : ((get : M St).run t1).1 = t1 := rfl
  have e1 : ((get : M St).run t1).2 = t1 := rfl
  rw [e0, e1]
  simp only [hres, hD]
  simp only [Bool.false_eq_true, ↓reduceIte, List.reverse_nil, List.forIn_nil, pure_bind, run_bind', e0, e1]
  rfl

theorem mbRest_true (n : Nat) (p : Pos) (dir : Dir) (sticky : Bool) (t1 : St) (r : RSt)
    (hres : resolve t1 p dir true = some (true, r)) (hD : r.toDestroy = []) :
    (mbRest n p dir sticky true).run t1 =
      (mbEnd n p dir true (r.toPush.zip (r.toPush.map t1.get)) r.toPush []
        ((forIn (r.toPush.zip (r.toPush.map t1.get)).reverse (([] : List BS), ([] : List Pos)) (realB2 n dir dir true)).run t1).1.1
        (((forIn (r.toPush.zip (r.toPush.map t1.get)).reverse (([] : List BS), ([] : List Pos)) (realB2 n dir dir true)).run t1).1.2 ++ [p.rel dir])).run
      ((pushReal n .headMoving (p.rel dir) (BS.moving sticky dir) (BS.head sticky dir false) dir true true).run
        ((forIn (r.toPush.zip (r.toPush.map t1.get)).reverse (([] : List BS), ([] : List Pos)) (realB2 n dir dir true)).run t1).2).2 := by
  unfold mbRest
  rw [run_bind']
  have e0 : ((get : M St).run t1).1 = t1 := rfl
  have e1 : ((get : M St).run t1).2 = t1 := rfl
  rw [e0, e1]
  simp only [hres, hD]
  simp only [↓reduceIte, List.reverse_nil, List.forIn_nil, pure_bind, run_bind', e0, e1]
  rfl

theorem mbCore_false (p : Pos) (dir : Dir) (sticky : Bool) (t1 : St) (r : RSt) :
    (mbCore p dir sticky false r).run t1 =
      (mbIdealEnd (r.toPush.zip (r.toPush.map t1.get))
        ((forIn (r.toPush.zip (r.toPush.map t1.get)).reverse ([] : List Pos) (idealB2 dir dir.opp false)).run t1).1).run
      ((forIn (r.toPush.zip (r.toPush.map t1.get)).reverse ([] : List Pos) (idealB2 dir dir.opp false)).run t1).2 := by
  unfold mbCore
  simp only [run_bind', Bool.false_eq_true, ↓reduceIte]
  rfl

theorem mbCore_true (p : Pos) (dir : Dir) (sticky : Bool) (t1 : St) (r : RSt) :
    (mbCore p dir sticky true r).run t1 =
      (mbIdealEnd (r.toPush.zip (r.toPush.map t1.get))
        (((forIn (r.toPush.zip (r.toPush.map t1.get)).reverse ([] : List Pos) (idealB2 dir dir true)).run t1).1 ++ [p.rel dir])).run
      ((pushIdeal (p.rel dir) (BS.moving sticky dir) (BS.head sticky dir false) dir true true).run
        ((forIn (r.toPush.zip (r.toPush.map t1.get)).reverse ([] : List Pos) (idealB2 dir dir true)).run t1).2).2 := by
  unfold mbCore
  simp only [run_bind', ↓reduceIte]
  rfl

end UM.Speed.X

/-! ## (from P2EraseF) -/
namespace UM.Speed.X
open UM UM.Speed

theorem rel_inj {x y : Pos} {d : Dir} (h : x.rel d = y.rel d) : x = y := by
  cases x; cases y; cases d <;> simp [Pos.rel, Dir.step] at h <;> simp [h] <;> omega

theorem pushed_hasBE {b : BS} (h : Pushed b = true) : b.hasBE = false := by
  cases b <;> simp_all [Pushed, BS.hasBE]

theorem hasBE_moving {b : BS} : b.hasBE = b.isMoving := by
  cases b <;> rfl

theorem beAt_none_of_nonBE {t : St} (hL : LiveMv t) {q : Pos} (h : (t.world q).hasBE = false) : t.beAt q = none := by
  cases hb : t.beAt q with
  | none => rfl
  | some b =>
    have := hL q (by rw [hb]; simp)
    rw [← hasBE_moving] at this
    rw [this] at h; cases h

theorem resolve_arm (s : St) (p : Pos) (d : Dir) (r : RSt) (h : resolve s p d true = some (true, r))
    (hD : r.toDestroy = []) : (s.world (p.rel d)).hasBE = false := by
  unfold resolve at h
  dsimp only at h
  simp only [RCtx.mk', ↓reduceIte] at h
  by_cases hp : (!s.isPushable (s.get (p.rel d)) (p.rel d) d false d) = true
  · rw [if_pos hp] at h
    split at h
    · simp at h
      rw [← h] at hD
      simp at hD
    · simp at h
  · have hp' : s.isPushable (s.get (p.rel d)) (p.rel d) d false d = true := by simpa using hp
    by_cases hair : (s.get (p.rel d)).isAir = true
    · have := isAir_eq _ hair
      show (s.get (p.rel d)).hasBE = false
      rw [this]; rfl
    · have hn : (s.get (p.rel d)).isAir = false := by simpa using hair
      have := pushed_of_pushable s _ _ _ _ _ hn hp'
      exact pushed_hasBE this


theorem sortInsert_mem {α} (key : α → Nat × Nat) (a : α) (l : List α) (x : α)
    (h : x ∈ sortByKey.insert key a l) : x = a ∨ x ∈ l := by
  induction l with
  | nil => simp [sortByKey.insert] at h; exact Or.inl h
  | cons b bs ih =>
    unfold sortByKey.insert at h
    split at h
    · simp at h; rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (by simp [h])
    · simp at h; rcases h with h | h
      · exact Or.inr (by simp [h])
      · rcases ih h with h' | h'
        · exact Or.inl h'
        · exact Or.inr (List.mem_cons_of_mem _ h')

theorem sortByKey_mem {α} (key : α → Nat × Nat) (l : List α) (x : α) (h : x ∈ sortByKey key l) : x ∈ l := by
  induction l with
  | nil => simp [sortByKey] at h
  | cons a as ih =>
    unfold sortByKey at h
    rcases sortInsert_mem key a _ x h with h' | h'
    · exact h' ▸ List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h')

theorem hmIterOrder_mem {β} (entries : List (Pos × β)) (removed : List Pos) (order : List (Pos × β))
    (h : hmIterOrder entries removed = some order) : ∀ x ∈ order, x ∈ entries ∧ x.1 ∉ removed := by
  unfold hmIterOrder at h
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h
    subst h
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨e, he, rfl⟩ := hx
    have := sortByKey_mem _ _ _ he
    rw [List.mem_filter] at this
    obtain ⟨h1, h2⟩ := this
    refine ⟨(List.of_mem_zip h1).1, ?_⟩
    simpa using h2


theorem entries_facts (toPush : List Pos) (f : Pos → BS) (pd : Dir) (hnd : toPush.Nodup) :
    ((toPush.zip (toPush.map f)).reverse.map (fun x => x.1.rel pd)).Nodup ∧
    ∀ x ∈ (toPush.zip (toPush.map f)).reverse, x.1 ∈ toPush := by
  have hm : (toPush.zip (toPush.map f)).map Prod.fst = toPush := by
    rw [List.map_fst_zip]; simp
  refine ⟨?_, ?_⟩
  · have h2 : (toPush.zip (toPush.map f)).map (fun x => x.1.rel pd) = toPush.map (fun q => q.rel pd) := by
      have := congrArg (List.map (fun q : Pos => q.rel pd)) hm
      rw [List.map_map] at this; exact this
    rw [List.map_reverse, h2]
    exact (List.reverse_perm _).nodup_iff.2 (List.Pairwise.map (fun q : Pos => q.rel pd) (fun a b hab h => hab (rel_inj h)) hnd)
  · intro x hx
    rw [List.mem_reverse] at hx
    exact (List.of_mem_zip hx).1

end UM.Speed.X

/-! ## (from P2EraseG) -/
namespace UM.Speed.X
open UM UM.Speed

theorem ok_push (n : Nat) (site : Site) (dest : Pos) (cached moved : BS) (dir : Dir) (ext src : Bool) {I a : St}
    (hok : Ok I a) (hw : (I.world dest).hasBE = false) (hb : I.beAt dest = none) :
    Ok ((pushIdeal dest cached moved dir ext src).run I).2 ((pushReal n site dest cached moved dir ext src).run a).2 := by
  rcases hok with ho | hq
  · exact Or.inl (pushReal_om _ _ _ _ _ _ _ _ a ho)
  · rcases pushStep n site dest cached moved dir ext src hq hw hb with h | h
    · exact Or.inl h
    · exact Or.inr h

theorem mbRest_main (n : Nat) (p : Pos) (dir : Dir) (sticky ext : Bool) (t1 : St) (r : RSt)
    (hL : LiveMv t1) (hres : resolve t1 p dir ext = some (true, r)) :
    Ok ((mbCore p dir sticky ext r).run t1).2 ((mbRest n p dir sticky ext).run t1).2 ∧
    ((mbRest n p dir sticky ext).run t1).1 = ((mbCore p dir sticky ext r).run t1).1 ∧
    (((mbCore p dir sticky ext r).run t1).1 = false → ((mbRest n p dir sticky ext).run t1).2.oos.isSome = true) := by
  obtain ⟨hD, hnd, -, hP, -, hcl⟩ := resolve_facts t1 p dir ext r hres
  obtain ⟨hnd', hmem⟩ := entries_facts r.toPush t1.get (if ext then dir else dir.opp) hnd
  have hcond : ∀ x ∈ (r.toPush.zip (r.toPush.map t1.get)).reverse,
      (t1.world (x.1.rel (if ext then dir else dir.opp))).hasBE = false ∧
      t1.beAt (x.1.rel (if ext then dir else dir.opp)) = none := by
    intro x hx
    have h0 : (t1.world (x.1.rel (if ext then dir else dir.opp))).hasBE = false := by
      rcases hcl x.1 (hmem x hx) with h | h
      · exact pushed_hasBE (hP _ h).1
      · show (t1.get _).hasBE = false
        rw [h]; rfl
    exact ⟨h0, beAt_none_of_nonBE hL h0⟩
  have hworld : ∀ x ∈ (r.toPush.zip (r.toPush.map t1.get)), (t1.world x.1).hasBE = false := by
    intro x hx
    exact pushed_hasBE (hP x.1 (List.of_mem_zip hx).1).1
  cases ext
  · rw [mbRest_false n p dir sticky t1 r hres hD, mbCore_false p dir sticky t1 r]
    obtain ⟨k1, k2, k3, k4⟩ := loop2_sim n dir (dir.opp) false (r.toPush.zip (r.toPush.map t1.get)).reverse (([] : List BS), ([] : List Pos)) t1 t1
      hnd' hcond (Or.inr (QB.refl t1))
    rw [k2]
    refine mbEnd_spec n p dir false _ r.toPush [] _ _ _ _ (fun order ho x hx => ?_) k1
    obtain ⟨hx1, hx2⟩ := hmIterOrder_mem _ _ _ ho x hx
    rw [k3] at hx2
    rw [(k4 x.1 (by simpa using hx2)).1]
    exact hworld x hx1
  · rw [mbRest_true n p dir sticky t1 r hres hD, mbCore_true p dir sticky t1 r]
    obtain ⟨k1, k2, k3, k4⟩ := loop2_sim n dir dir true (r.toPush.zip (r.toPush.map t1.get)).reverse (([] : List BS), ([] : List Pos)) t1 t1
      hnd' hcond (Or.inr (QB.refl t1))
    have harm : (t1.world (p.rel dir)).hasBE = false := resolve_arm t1 p dir r hres hD
    have harm_nd : p.rel dir ∉ (r.toPush.zip (r.toPush.map t1.get)).reverse.map (fun x => x.1.rel dir) := by
      intro h
      obtain ⟨x, hx, hxe⟩ := List.mem_map.1 h
      exact (hP x.1 (hmem x hx)).2 (rel_inj hxe)
    have hk := k4 _ harm_nd
    have ok4 := ok_push n .headMoving (p.rel dir) (BS.moving sticky dir) (BS.head sticky dir false) dir true true k1
      (by rw [hk.1]; exact harm) (hk.2 (beAt_none_of_nonBE hL harm))
    rw [k2]
    refine mbEnd_spec n p dir true _ r.toPush [] _ _ _ _ (fun order ho x hx => ?_) ok4
    obtain ⟨hx1, hx2⟩ := hmIterOrder_mem _ _ _ ho x hx
    rw [k3] at hx2
    simp only [List.nil_append, List.mem_append, List.mem_singleton, not_or] at hx2
    rw [pushIdeal_world]
    simp only [updFun, hx2.2, ↓reduceIte]
    rw [(k4 x.1 hx2.1).1]
    exact hworld x hx1

end UM.Speed.X

/-! ## (from P2EraseH) -/
namespace UM.Speed.X
open UM UM.Speed

theorem mbRest_om (n p dir sticky ext) : Pres OR (mbRest n p dir sticky ext) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := engOR n
  unfold mbRest
  repeat' pres_step ORprim


theorem QB.live {a b : St} (h : QB a b) (hL : LiveMv a) : LiveMv b := by
  intro p hp
  rw [h.qs.2.1 p] at hp
  have h1 := hL p hp
  have h2 := hasBE_cr (h.2.1 p)
  rw [hasBE_moving, hasBE_moving, h1] at h2
  exact h2.symm

theorem QB.beOK {a b : St} (h : QB a b) (hok : BeOK a) : BeOK b := by
  refine ⟨fun p id hid => ?_, fun p id hid hr => ?_⟩
  · rcases h.2.2 p with e | ⟨e, _⟩
    · rw [e] at hid; rw [h.1]; exact hok.1 p id hid
    · rw [e] at hid; cases hid
  · rcases h.2.2 p with e | ⟨e, _⟩
    · rw [e] at hid; rw [h.1] at hr ⊢; exact hok.2 p id hid hr
    · rw [e] at hid; cases hid

def mbPre (n : Nat) (p : Pos) (dir : Dir) (ext : Bool) (t : St) : St :=
  if ext then t else
    match t.world (p.rel dir) with
    | .head .. => ((setBlock n .armToAir (p.rel dir) .air 276 512).run t).2
    | _ => t

theorem mbPre_ok (n : Nat) (p : Pos) (dir : Dir) (ext : Bool) (t : St) :
    Ok t (mbPre n p dir ext t) ∧ (ext = true → mbPre n p dir ext t = t) := by
  unfold mbPre
  cases ext
  · refine ⟨?_, fun h => absurd h (by simp)⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hh : t.world (p.rel dir) with
    | head a b c =>
      simp only []
      have hb : (t.world (p.rel dir)).hasBE = false := by rw [hh]; rfl
      rcases setBlock_specX n .armToAir (p.rel dir) .air 276 512 t hb (fun h => by simp [BS.hasBE] at h) with h | h
      · exact Or.inl h
      · refine Or.inr ((?_ : QB t (wr t (p.rel dir) .air)).trans (QB.of_Qx h))
        refine ⟨rfl, fun q => ?_, fun q => Or.inl rfl⟩
        show CR (t.world q) (updFun t.world (p.rel dir) .air q)
        by_cases hq : q = p.rel dir
        · subst hq
          simp only [updFun, ↓reduceIte]
          rw [hh]
          exact Or.inr (Or.inr ⟨Or.inr (Or.inl ⟨a, b, c, rfl⟩), rfl⟩)
        · simp only [updFun, hq, ↓reduceIte]; exact CR_refl _
    | _ => exact Or.inr (QB.refl t)
  · exact ⟨Or.inr (QB.refl t), fun _ => rfl⟩

end UM.Speed.X

/-! ## (from P2Erase) -/
/-
  UM.Speed.P2Erase : [E1] `qsSetBlock : QsSetBlock` and [E2] `mbSplit : MbSplit`, plus the variant
  `mbSplit' : MbSplit'` (extra hypothesis `BeOK t`, extra conclusion `BeOK t1`).
  Machinery in P2EraseA..H (namespace UM.Speed.X): `QB` = `Qs` + lazy-clean relation on the BE map;
  `Ok I s` = out of scope, or QB-below the ideal state `I`.
-/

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
