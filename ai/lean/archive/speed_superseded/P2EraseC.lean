import UM.Speed.P2EraseB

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
