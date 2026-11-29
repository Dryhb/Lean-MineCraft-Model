import UM.Speed.P2EraseA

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
