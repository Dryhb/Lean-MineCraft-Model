/-
  UM.Speed.P2Op : operational lemmas about the engine's primitive writes (setBlock etc.) in the
  situations of phase 2.  Cascades are quiet (Quiet.lean, `SQ`).
-/
import UM.Speed.P2Core
import UM.Speed.Quiet

namespace UM.Speed
open UM

/-- the state with cell `p` overwritten (log untouched). -/
def wr (t : St) (p : Pos) (st : BS) : St := { t with world := updFun t.world p st }

/-- the tail of `chunkSet` after the write -/
def chunkRest (n : Nat) (site : Site) (p : Pos) (st : BS) (flags : Nat) (old : BS) : M (Option BS) := do
  let changed := old.btype != st.btype
  let moved := bit flags 64
  if changed && old.hasBE then
    if !bit flags 256 then
      match ← getBE p with
      | some id => beFinalTick n id
      | none => pure ()
    removeBlockEntity p
  if changed && (bit flags 1 || moved) then affectRemoval n old p moved
  if (← getS p).btype != st.btype then return none
  if !bit flags 512 then onPlace n st p old moved
  if st.hasBE && (← getS p).btype == st.btype then
    match ← getBE p with
    | none => pure ()
    | some id => do beSet id fun b => { b with cached := st }; updateTicker id
  return some old

theorem chunkSet_eqD (n : Nat) (site : Site) (p : Pos) (st : BS) (flags : Nat) :
    chunkSet (n+1) site p st flags =
      (do let old ← getS p
          if old == st then return none
          writeCell site p old st
          chunkRest n site p st flags old) := by
  rw [chunkSet.eq_2]
  rfl

theorem getBE_none (p : Pos) (t : St) (h : t.beAt p = none) : ((getBE p).run t).1 = none := by
  unfold St.beAt at h
  unfold getBE
  rw [getA']
  cases hm : t.beMap p with
  | none => simp [hm]; rfl
  | some id =>
    rw [hm] at h
    by_cases hr : t.bes[id]!.removed = true
    · simp [hm, hr, StateT.run_bind, StateT.run_modify]; rfl
    · simp [hr] at h

/-- the last part of the tail -/
def chunkTail2 (p : Pos) (st : BS) (old : BS) : M (Option BS) := do
  let z ← getS p
  if st.hasBE && z.btype == st.btype then
    match ← getBE p with
    | none => pure ()
    | some id => do beSet id fun b => { b with cached := st }; updateTicker id
  return some old

/-- the tail of `chunkRest` -/
def chunkTailD (n : Nat) (p : Pos) (st : BS) (fl : Nat) (old : BS) : M (Option BS) := do
  let y ← getS p
  if y.btype != st.btype then return none
  if !bit fl 512 then onPlace n st p old (bit fl 64)
  chunkTail2 p st old

theorem chunkRest_eq (n : Nat) (site : Site) (p : Pos) (st : BS) (fl : Nat) (old : BS) (hb : old.hasBE = false) :
    chunkRest n site p st fl old =
      (do if (old.btype != st.btype && (bit fl 1 || bit fl 64)) = true then affectRemoval n old p (bit fl 64)
          chunkTailD n p st fl old) := by
  unfold chunkRest chunkTailD chunkTail2
  simp only [hb, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

theorem chunkTail2_sq (p : Pos) (st : BS) (old : BS) :
    Sq (fun s => st.hasBE = true → s.beAt p = none) (chunkTail2 p st old) := by
  unfold chunkTail2
  refine Sq_getS p fun z => ?_
  refine Sq_ite ?_ ?_
  · refine Sq_bind_K (fun x _ _ => x = none) (fun s hs => ⟨Sq_getBE p s trivial, ?_⟩) fun x => ?_
    · apply getBE_none; apply hs.1.1; exact (Bool.and_eq_true_iff.1 hs.2).1
    · intro s1 ⟨s, hs, hq, hx⟩
      subst hx
      exact Qs.refl s1
  · exact Sq_pure _ _

theorem chunkTailD_sq (n : Nat) (ih : SQ n) (p : Pos) (st : BS) (fl : Nat) (old : BS) :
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
      · refine Sq.mono ?_ (chunkTail2_sq p st old)
        rintro s1 ⟨s, ⟨⟨h1, _⟩, _⟩, hq⟩ hy
        rw [hq.2.1 p]; exact h1 hy
    · refine Sq.mono ?_ (chunkTail2_sq p st old)
      intro s hs; exact hs.1.1
  refine Sq.mono ?_ hbt
  intro s hs
  exact ⟨hs.1.1, hs.1.2, hs.2⟩

theorem chunkSet_spec (n : Nat) (site : Site) (p : Pos) (st : BS) (fl : Nat) (t : St)
    (hb : (t.world p).hasBE = false) (hbe : st.hasBE = true → t.beAt p = none) :
    Qs (wr t p st) ((chunkSet (n+1) site p st fl).run t).2 := by
  have ih := SQ.all n
  rw [chunkSet_eqD]
  have e0 : ∀ (f : BS → M (Option BS)), ((getS p >>= f).run t) = (f (t.world p)).run t := fun f => rfl
  rw [e0]
  by_cases h : (t.world p == st) = true
  · have h' : t.world p = st := by simpa using h
    rw [if_pos h]
    refine Qs.of_same rfl rfl ?_
    show t.world = updFun t.world p st
    funext q; by_cases hq : q = p
    · subst hq; simp [updFun, h']
    · simp [updFun, hq]
  · rw [if_neg h]
    show Qs (wr t p st) ((chunkRest n site p st fl (t.world p)
      ).run { t with world := updFun t.world p st, log := .write p (t.world p) st site :: t.log }).2
    rw [chunkRest_eq n site p st fl _ hb]
    have hT : Sq (fun s => st.hasBE = true → s.beAt p = none) (chunkTailD n p st fl (t.world p)) :=
      chunkTailD_sq n ih p st fl _
    have hs : Sq (fun s => st.hasBE = true → s.beAt p = none)
        (if (((t.world p).btype != st.btype) && (bit fl 1 || bit fl 64)) = true then
            (affectRemoval n (t.world p) p (bit fl 64) >>= fun _ => chunkTailD n p st fl (t.world p))
          else chunkTailD n p st fl (t.world p)) :=
      Sq_ite (Sq_bind (Sq_true (ih.affectRemoval _ _ _))
        (fun _ => Sq.mono (fun s1 ⟨s, hs, hq⟩ hy => by rw [hq.2.1 p]; exact hs.1 hy) hT))
        (Sq.mono (fun s hs => hs.1) hT)
    have := hs { t with world := updFun t.world p st, log := .write p (t.world p) st site :: t.log } (fun hy => hbe hy)
    exact (Qs.of_same (a := wr t p st) (b := { t with world := updFun t.world p st, log := .write p (t.world p) st site :: t.log }) rfl rfl rfl).trans this

theorem outOfFuel_oos {α} [Inhabited α] (s : St) : ((outOfFuel : M α).run s).2.oos.isSome = true := by
  unfold outOfFuel setOos
  show (if s.oos.isNone = true then ({ s with oos := some "fuel" } : St) else s).oos.isSome = true
  by_cases h : s.oos.isNone = true
  · simp [h]
  · simp only [h]; cases hh : s.oos <;> simp_all

def setBlockRest (n : Nat) (p : Pos) (st : BS) (flags : Nat) (limit : Int) (r : Option BS) : M Bool :=
  match r with
  | none => return false
  | some old => do
    if (← getS p) == st then
      if bit flags 1 then updateNeighborsAt n p old.btype
      if !bit flags 16 && limit > 0 then
        updateNeighbourShapes n st p (clr flags 33) (limit - 1)
    return true

theorem setBlock_eq (n : Nat) (site : Site) (p : Pos) (st : BS) (flags : Nat) (limit : Int) :
    setBlock (n+1) site p st flags limit =
      (chunkSet n site p st flags >>= fun r => setBlockRest n p st flags limit r) := by
  rw [setBlock.eq_2]
  rfl

theorem setBlockRest_sq (n : Nat) (ih : SQ n) (p : Pos) (st : BS) (flags : Nat) (limit : Int) (r : Option BS) :
    Sq (fun _ => True) (setBlockRest n p st flags limit r) := by
  unfold setBlockRest
  split
  · exact Sq_pure _ _
  · rename_i old
    refine Sq_true (Sq0_bind (Sq0_getS p) fun y => ?_)
    sq0

theorem setBlock_spec (n : Nat) (site : Site) (p : Pos) (st : BS) (fl : Nat) (lim : Int) (t : St)
    (hb : (t.world p).hasBE = false) (hbe : st.hasBE = true → t.beAt p = none) :
    ((setBlock (n+1) site p st fl lim).run t).2.oos.isSome = true ∨
      Qs (wr t p st) ((setBlock (n+1) site p st fl lim).run t).2 := by
  rw [setBlock_eq]
  cases n with
  | zero =>
    left
    rw [chunkSet.eq_1]
    show ((setBlockRest 0 p st fl lim none).run ((outOfFuel : M (Option BS)).run t).2).2.oos.isSome = true
    exact outOfFuel_oos (α := Option BS) t
  | succ m =>
    right
    have h1 := chunkSet_spec m site p st fl t hb hbe
    have h2 := setBlockRest_sq (m+1) (SQ.all _) p st fl lim ((chunkSet (m+1) site p st fl).run t).1
      ((chunkSet (m+1) site p st fl).run t).2 trivial
    exact h1.trans h2

/-- the piston arm of `triggerEvent` (copied verbatim). -/
def pistonEv (n : Nat) (sticky : Bool) (dir : Dir) (p : Pos) (b0 b1 : Nat) : M Bool := do
  let extendedState := BS.piston sticky dir true
  let sig := (← get).pistonSignal p dir
  if sig && (b0 == 1 || b0 == 2) then
    discard <| setBlock n .pistonRecheck p extendedState 2 512
    return false
  if !sig && b0 == 0 then return false
  if b0 == 0 then
    if !(← moveBlocks n p dir sticky true) then return false
    discard <| setBlock n .pistonExtended p extendedState 67 512
    return true
  else if b0 == 1 || b0 == 2 then
    match ← getBE (p.rel dir) with
    | some id => beFinalTick n id
    | none => pure ()
    let mp := BS.moving sticky dir
    discard <| setBlock n .pistonToMoving p mp 276 512
    let id ← newBE p mp (.piston sticky (Dir.from3d (b1 &&& 7)) false) dir false true
    setBlockEntity id
    updateNeighborsAt n p .moving
    updateNeighbourShapes n mp p 2 512
    if sticky then
      let two := p.rel dir 2
      let ms ← getS two
      let mut piece := false
      match ms with
      | .moving .. =>
        match ← getBE two with
        | some j =>
          let e ← beOf j
          if e.dir == dir && e.extending then
            beFinalTick n j
            piece := true
        | none => pure ()
      | _ => pure ()
      if !piece then
        let s ← get
        if b0 != 1 || ms.isAir || !s.isPushable ms two dir.opp false dir
           || (ms.pushReaction != .pushPull && ms.btype != .piston && ms.btype != .stickyPiston) then
          discard <| setBlock n .removeBlock (p.rel dir) .air 3 512
        else discard <| moveBlocks n p dir sticky false
    else
      discard <| setBlock n .removeBlock (p.rel dir) .air 3 512
    return true
  else return true

theorem triggerEvent_piston (n : Nat) (sticky : Bool) (dir : Dir) (e : Bool) (p : Pos) (b0 b1 : Nat) :
    triggerEvent (n+1) (.piston sticky dir e) p b0 b1 = pistonEv n sticky dir p b0 b1 := by
  rw [triggerEvent.eq_2]
  rfl

end UM.Speed
