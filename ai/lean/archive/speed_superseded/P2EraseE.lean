import UM.Speed.P2EraseD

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
