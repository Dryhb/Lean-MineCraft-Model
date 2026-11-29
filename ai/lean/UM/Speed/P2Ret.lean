import UM.Speed.P2Split
import UM.Speed.P2Erase
import UM.Speed.P3
import UM.Speed.P2Shadow
import UM.Speed.P2Acq

/-! ## (from P2RetDec) -/
namespace UM.Speed.Ret
open UM UM.Speed

/-- the tail of the retraction after the neighbour updates (R4/R5/R6 of the design). -/
def retTail (n : Nat) (sticky : Bool) (dir : Dir) (p : Pos) (b0 : Nat) : M Bool := do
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

/-- R2, R3 and the tail. -/
def retRest (n : Nat) (sticky : Bool) (dir : Dir) (p : Pos) (b0 b1 : Nat) : M Bool := do
  let mp := BS.moving sticky dir
  discard <| setBlock n .pistonToMoving p mp 276 512
  let id ← newBE p mp (.piston sticky (Dir.from3d (b1 &&& 7)) false) dir false true
  setBlockEntity id
  updateNeighborsAt n p .moving
  updateNeighbourShapes n mp p 2 512
  retTail n sticky dir p b0

def retBody (n : Nat) (sticky : Bool) (dir : Dir) (p : Pos) (b0 b1 : Nat) : M Bool := do
  match ← getBE (p.rel dir) with
  | some id => do beFinalTick n id; retRest n sticky dir p b0 b1
  | none => retRest n sticky dir p b0 b1

theorem run_pistonEv_ret (n : Nat) (sticky : Bool) (dir : Dir) (p : Pos) (b0 b1 : Nat) (t : St)
    (hs : t.pistonSignal p dir = false) (hb : b0 = 1 ∨ b0 = 2) :
    (pistonEv n sticky dir p b0 b1).run t = (retBody n sticky dir p b0 b1).run t := by
  unfold pistonEv
  rw [getA']
  have : (b0 == 1 || b0 == 2) = true := by rcases hb with h | h <;> simp [h]
  have h0 : (b0 == 0) = false := by rcases hb with h | h <;> simp [h]
  simp only [hs, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, h0, this, Bool.false_or, Bool.or_true, Bool.not_true, ite_true, ite_false]
  rfl

/-- R1: finish the block entity at the arm cell. -/
def retA (n : Nat) (dir : Dir) (p : Pos) : M Unit := do
  match ← getBE (p.rel dir) with
  | some id => beFinalTick n id
  | none => pure ()

theorem retBody_run (n : Nat) (sticky : Bool) (dir : Dir) (p : Pos) (b0 b1 : Nat) (t : St) :
    (retBody n sticky dir p b0 b1).run t =
      (retRest n sticky dir p b0 b1).run ((retA n dir p).run t).2 := by
  have e1 : (retBody n sticky dir p b0 b1).run t =
      (match ((getBE (p.rel dir)).run t).1 with
        | some id => (do beFinalTick n id; retRest n sticky dir p b0 b1 : M Bool)
        | none => retRest n sticky dir p b0 b1).run ((getBE (p.rel dir)).run t).2 := rfl
  have e2 : ((retA n dir p).run t).2 =
      ((match ((getBE (p.rel dir)).run t).1 with
        | some id => beFinalTick n id
        | none => pure () : M Unit).run ((getBE (p.rel dir)).run t).2).2 := rfl
  rw [e1, e2]
  generalize ((getBE (p.rel dir)).run t).1 = o
  generalize ((getBE (p.rel dir)).run t).2 = t'
  cases o <;> rfl


def retP2a (n : Nat) (sticky : Bool) (dir : Dir) (p : Pos) : M Unit :=
  discard <| setBlock n .pistonToMoving p (BS.moving sticky dir) 276 512

def retP2b (sticky : Bool) (dir : Dir) (p : Pos) (b1 : Nat) : M Unit := do
  let id ← newBE p (BS.moving sticky dir) (.piston sticky (Dir.from3d (b1 &&& 7)) false) dir false true
  setBlockEntity id

def retP3 (n : Nat) (sticky : Bool) (dir : Dir) (p : Pos) : M Unit := do
  updateNeighborsAt n p .moving
  updateNeighbourShapes n (BS.moving sticky dir) p 2 512

theorem retRest_eq (n : Nat) (sticky : Bool) (dir : Dir) (p : Pos) (b0 b1 : Nat) :
    retRest n sticky dir p b0 b1 =
      (retP2a n sticky dir p >>= fun _ => retP2b sticky dir p b1 >>= fun _ => retP3 n sticky dir p >>= fun _ =>
        retTail n sticky dir p b0) := rfl

theorem frame_retA (n : Nat) (dir : Dir) (p : Pos) : Pres Frame (retA n dir p) := by
  have P := frameTickOK.toPrimOK
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := engP P n
  unfold retA
  repeat' pres_step P

theorem frame_retP2a (n : Nat) (sticky : Bool) (dir : Dir) (p : Pos) : Pres Frame (retP2a n sticky dir p) := by
  have P := frameTickOK.toPrimOK
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := engP P n
  unfold retP2a
  repeat' pres_step P

theorem frame_retP2b (sticky : Bool) (dir : Dir) (p : Pos) (b1 : Nat) : Pres Frame (retP2b sticky dir p b1) := by
  have P := frameTickOK.toPrimOK
  unfold retP2b
  repeat' pres_basic P

theorem frame_retP3 (n : Nat) (sticky : Bool) (dir : Dir) (p : Pos) : Pres Frame (retP3 n sticky dir p) := by
  have P := frameTickOK.toPrimOK
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := engP P n
  unfold retP3
  repeat' pres_step P

theorem frame_retTail (n : Nat) (sticky : Bool) (dir : Dir) (p : Pos) (b0 : Nat) :
    Pres Frame (retTail n sticky dir p b0) := by
  have P := frameTickOK.toPrimOK
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := engP P n
  unfold retTail
  repeat' pres_step P


def tailR (n : Nat) (dir : Dir) (p : Pos) (b0 : Nat) (sticky : Bool) (ms : BS) : M Bool := do
  let s ← get
  if b0 != 1 || ms.isAir || !s.isPushable ms (p.rel dir 2) dir.opp false dir
     || (ms.pushReaction != .pushPull && ms.btype != .piston && ms.btype != .stickyPiston) then
    discard <| setBlock n .removeBlock (p.rel dir) .air 3 512
    pure true
  else
    discard <| moveBlocks n p dir sticky false
    pure true

def tailS (n : Nat) (dir : Dir) (p : Pos) (b0 : Nat) : M Bool := do
  let ms ← getS (p.rel dir 2)
  match ms with
  | .moving .. => do
    match ← getBE (p.rel dir 2) with
    | some j => do
      let e ← beOf j
      if e.dir == dir && e.extending then
        beFinalTick n j
        pure true
      else tailR n dir p b0 true ms
    | none => tailR n dir p b0 true ms
  | _ => tailR n dir p b0 true ms

theorem retTail_true (n : Nat) (dir : Dir) (p : Pos) (b0 : Nat) :
    retTail n true dir p b0 = tailS n dir p b0 := by
  unfold retTail
  simp only [ite_true]
  rfl

theorem retTail_false (n : Nat) (dir : Dir) (p : Pos) (b0 : Nat) :
    retTail n false dir p b0 = (setBlock n .removeBlock (p.rel dir) .air 3 512 >>= fun _ => pure true) := by
  unfold retTail
  simp only [Bool.false_eq_true, ite_false]
  rfl

theorem tailR_run_set (n : Nat) (dir : Dir) (p : Pos) (b0 : Nat) (sticky : Bool) (ms : BS) (u : St)
    (h : (b0 != 1 || ms.isAir || !u.isPushable ms (p.rel dir 2) dir.opp false dir
     || (ms.pushReaction != .pushPull && ms.btype != .piston && ms.btype != .stickyPiston)) = true) :
    ((tailR n dir p b0 sticky ms).run u).2 = ((setBlock n .removeBlock (p.rel dir) .air 3 512).run u).2 := by
  unfold tailR
  show ((if (b0 != 1 || ms.isAir || !u.isPushable ms (p.rel dir 2) dir.opp false dir
     || (ms.pushReaction != .pushPull && ms.btype != .piston && ms.btype != .stickyPiston)) = true then
    (discard (setBlock n .removeBlock (p.rel dir) .air 3 512) >>= fun _ => pure true : M Bool)
  else (discard (moveBlocks n p dir sticky false) >>= fun _ => pure true : M Bool)).run u).2 = _
  rw [if_pos h]; rfl

theorem tailR_run_move (n : Nat) (dir : Dir) (p : Pos) (b0 : Nat) (sticky : Bool) (ms : BS) (u : St)
    (h : ¬ (b0 != 1 || ms.isAir || !u.isPushable ms (p.rel dir 2) dir.opp false dir
     || (ms.pushReaction != .pushPull && ms.btype != .piston && ms.btype != .stickyPiston)) = true) :
    ((tailR n dir p b0 sticky ms).run u).2 = ((moveBlocks n p dir sticky false).run u).2 := by
  unfold tailR
  show ((if (b0 != 1 || ms.isAir || !u.isPushable ms (p.rel dir 2) dir.opp false dir
     || (ms.pushReaction != .pushPull && ms.btype != .piston && ms.btype != .stickyPiston)) = true then
    (discard (setBlock n .removeBlock (p.rel dir) .air 3 512) >>= fun _ => pure true : M Bool)
  else (discard (moveBlocks n p dir sticky false) >>= fun _ => pure true : M Bool)).run u).2 = _
  rw [if_neg h]; rfl


def tailM (n : Nat) (dir : Dir) (p : Pos) (b0 : Nat) (ms : BS) : M Bool :=
  match ms with
  | .moving .. => do
    match ← getBE (p.rel dir 2) with
    | some j => do
      let e ← beOf j
      if e.dir == dir && e.extending then
        beFinalTick n j
        pure true
      else tailR n dir p b0 true ms
    | none => tailR n dir p b0 true ms
  | _ => tailR n dir p b0 true ms

theorem tailS_eq (n : Nat) (dir : Dir) (p : Pos) (b0 : Nat) (t : St) :
    (tailS n dir p b0).run t = (tailM n dir p b0 (t.world (p.rel dir 2))).run t := rfl

theorem tailM_nm (n : Nat) (dir : Dir) (p : Pos) (b0 : Nat) (ms : BS) (h : ms.isMoving = false) :
    tailM n dir p b0 ms = tailR n dir p b0 true ms := by
  cases ms <;> simp_all [tailM, BS.isMoving]

theorem bind_run' {α β} (m : M α) (f : α → M β) (s : St) :
    (m >>= f).run s = (f (m.run s).1).run (m.run s).2 := rfl

def tailK (n : Nat) (dir : Dir) (p : Pos) (b0 : Nat) (ms : BS) (o : Option Nat) : M Bool :=
  match o with
  | some j => do
    let e ← beOf j
    if e.dir == dir && e.extending then
      beFinalTick n j
      pure true
    else tailR n dir p b0 true ms
  | none => tailR n dir p b0 true ms

theorem tailM_moving (n : Nat) (dir : Dir) (p : Pos) (b0 : Nat) (a : Bool) (f : Dir) :
    tailM n dir p b0 (.moving a f) = (getBE (p.rel dir 2) >>= tailK n dir p b0 (.moving a f)) := rfl

theorem tailM_none (n : Nat) (dir : Dir) (p : Pos) (b0 : Nat) (a : Bool) (f : Dir) (t : St)
    (h : ((getBE (p.rel dir 2)).run t).1 = none) :
    ((tailM n dir p b0 (.moving a f)).run t).2 =
      ((tailR n dir p b0 true (.moving a f)).run ((getBE (p.rel dir 2)).run t).2).2 := by
  rw [tailM_moving, bind_run', h]
  rfl

theorem tailM_some (n : Nat) (dir : Dir) (p : Pos) (b0 : Nat) (a : Bool) (f : Dir) (t : St) (j : Nat)
    (h : ((getBE (p.rel dir 2)).run t).1 = some j) (t' : St) (ht' : ((getBE (p.rel dir 2)).run t).2 = t') :
    ((tailM n dir p b0 (.moving a f)).run t).2 =
      (if (t'.bes[j]!.dir == dir && t'.bes[j]!.extending) = true then
        ((beFinalTick n j).run t').2
       else ((tailR n dir p b0 true (.moving a f)).run t').2) := by
  rw [tailM_moving, bind_run', h, ht']
  show (((do let e ← beOf j
             if e.dir == dir && e.extending then
               beFinalTick n j
               pure true
             else tailR n dir p b0 true (.moving a f) : M Bool)).run t').2 = _
  show (((fun e => (if e.dir == dir && e.extending then
               (beFinalTick n j >>= fun _ => pure true)
             else tailR n dir p b0 true (.moving a f) : M Bool)) t'.bes[j]!).run t').2 = _
  by_cases hc : (t'.bes[j]!.dir == dir && t'.bes[j]!.extending) = true
  · simp only [hc, if_true]; rfl
  · simp only [hc, if_false]; rfl

end UM.Speed.Ret

/-! ## (from P2RetBE) -/
namespace UM.Speed.Ret
open UM UM.Speed

/-- every live block entity knows its position. -/
def GP (t : St) : Prop := ∀ q be, t.beAt q = some be → be.pos = q
/-- every live block entity sits on a moving cell. -/
def GM (t : St) : Prop := ∀ q, t.beAt q ≠ none → (t.world q).isMoving = true
def Sz (t : St) : Prop := ∀ q id, t.beMap q = some id → id < t.bes.size
def MO (t : St) : Prop := ∀ id, id < t.bes.size → (t.bes[id]!.moved).isMoving = false

structure GS (t : St) : Prop where
  gp : GP t
  gm : GM t
  sz : Sz t
  mo : MO t

/-- bookkeeping relation: the heap keeps its size and its `moved` fields, the map only loses entries. -/
def Rm (a b : St) : Prop :=
  b.bes.size = a.bes.size ∧ (∀ q, b.beMap q = none ∨ b.beMap q = a.beMap q) ∧
    ∀ id, id < a.bes.size → b.bes[id]!.moved = a.bes[id]!.moved

theorem Rm.refl (a : St) : Rm a a := ⟨rfl, fun _ => Or.inr rfl, fun _ _ => rfl⟩
theorem Rm.trans {a b c : St} (h1 : Rm a b) (h2 : Rm b c) : Rm a c := by
  refine ⟨h2.1.trans h1.1, fun q => ?_, fun id hid => ?_⟩
  · rcases h2.2.1 q with h | h
    · exact Or.inl h
    · rcases h1.2.1 q with h' | h'
      · exact Or.inl (h.trans h')
      · exact Or.inr (h.trans h')
  · rw [h2.2.2 id (by rw [h1.1]; exact hid), h1.2.2 id hid]

theorem Rm.sz {a b : St} (h : Rm a b) (ha : Sz a) : Sz b := by
  intro q id hq
  rcases h.2.1 q with h' | h'
  · rw [h'] at hq; cases hq
  · rw [h'] at hq; rw [h.1]; exact ha q id hq

theorem Rm.mo {a b : St} (h : Rm a b) (ha : MO a) : MO b := by
  intro id hid
  rw [h.1] at hid
  rw [h.2.2 id hid]; exact ha id hid

theorem qx_rm {a b : St} (h : X.Qx a b) : Rm a b := by
  refine ⟨by rw [h.1.1], fun q => ?_, fun id _ => by rw [h.1.1]⟩
  rcases h.2.2 q with h' | ⟨h', _⟩
  · exact Or.inr h'
  · exact Or.inl h'

theorem GS_of_inv {s : St} (h : Inv s) : GS s := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q be hq
    unfold St.beAt at hq
    cases hm : s.beMap q with
    | none => simp [hm] at hq
    | some id =>
      simp only [hm] at hq
      by_cases hr : s.bes[id]!.removed = true
      · simp [hr] at hq
      · have hr' : s.bes[id]!.removed = false := by simpa using hr
        simp [hr'] at hq
        rw [← hq]; exact (h.mapLive q id hm hr').1
  · intro q hq
    unfold St.beAt at hq
    cases hm : s.beMap q with
    | none => simp [hm] at hq
    | some id =>
      simp only [hm] at hq
      by_cases hr : s.bes[id]!.removed = true
      · simp [hr] at hq
      · have hr' : s.bes[id]!.removed = false := by simpa using hr
        exact (h.mapLive q id hm hr').2.1
  · exact fun q id hq => h.mapSize q id hq
  · exact fun id hid => h.movedOK id hid

/-- cascade-like step that may in addition clear the block entity at `c`. -/
def Qy (c : Pos) (a b : St) : Prop :=
  (∀ q, CR (a.world q) (b.world q)) ∧ (∀ q, q ≠ c → b.beAt q = a.beAt q) ∧
    (b.beAt c = none ∨ b.beAt c = a.beAt c) ∧ Rm a b

theorem Qy.of_Qx (c : Pos) {a b : St} (h : X.Qx a b) : Qy c a b :=
  ⟨h.1.2.2, fun q _ => h.1.2.1 q, Or.inr (h.1.2.1 c), qx_rm h⟩

theorem Qy.trans {c : Pos} {a b d : St} (h1 : Qy c a b) (h2 : Qy c b d) : Qy c a d := by
  refine ⟨fun q => CR_trans (h1.1 q) (h2.1 q), fun q hq => (h2.2.1 q hq).trans (h1.2.1 q hq), ?_, h1.2.2.2.trans h2.2.2.2⟩
  rcases h2.2.2.1 with h | h
  · exact Or.inl h
  · rcases h1.2.2.1 with h' | h'
    · exact Or.inl (h.trans h')
    · exact Or.inr (h.trans h')

theorem Qy.gs {c : Pos} {a b : St} (h : Qy c a b) (ha : GS a) : GS b := by
  refine ⟨?_, ?_, h.2.2.2.sz ha.sz, h.2.2.2.mo ha.mo⟩
  · intro q be hq
    by_cases hqc : q = c
    · subst hqc
      rcases h.2.2.1 with h' | h'
      · rw [h'] at hq; cases hq
      · rw [h'] at hq; exact ha.gp q be hq
    · rw [h.2.1 q hqc] at hq; exact ha.gp q be hq
  · intro q hq
    have hmv : ∀ q, a.beAt q ≠ none → (b.world q).isMoving = true := by
      intro q hq'
      rw [← CR_isMoving (h.1 q)]; exact ha.gm q hq'
    by_cases hqc : q = c
    · subst hqc
      rcases h.2.2.1 with h' | h'
      · exact absurd h' hq
      · exact hmv q (by rw [← h']; exact hq)
    · exact hmv q (by rw [← h.2.1 q hqc]; exact hq)

end UM.Speed.Ret

/-! ## (from P2RetFT) -/
namespace UM.Speed.Ret
open UM UM.Speed

def ftJp (k : Nat) (be : BE) (ns : BS) : M Unit := do
  discard <| setBlock k (if be.source = true then Site.finalTick else Site.finalTickPlace) be.pos ns 3 512
  addAndRun k (Upd.simple be.pos ns.btype)

def ftMid (k : Nat) (be : BE) : M Unit := do
  if be.source = true then ftJp k be BS.air
  else do
    let ns ← updateFromNeighbourShapes be.moved be.pos
    ftJp k be ns

def ftAfter (k : Nat) (be : BE) : M Unit := do
  match ← getS be.pos with
  | .moving .. => ftMid k be
  | _ => pure ()

def ftBodyB (k id : Nat) (be : BE) : M Unit :=
  if be.hasLevel && decide (be.progressO < 2) then do
    beSet id fun b => { b with progress := 2, progressO := 2 }
    removeBlockEntity be.pos
    beSet id fun b => { b with removed := true }
    ftAfter k be
  else pure ()

def ftBody (k id : Nat) : M Unit := do
  let be ← beOf id
  ftBodyB k id be

theorem ft_eq (k id : Nat) : beFinalTick (k+1) id = ftBody k id := by
  rw [beFinalTick.eq_2]
  rfl

/-- the state after the three block-entity operations of `beFinalTick`. -/
def ftC (t : St) (id : Nat) (x : Pos) : St :=
  let S1 : St := { t with bes := t.bes.modify id (fun b => { b with progress := 2, progressO := 2 }) }
  let T := ((removeBlockEntity x).run S1).2
  { T with bes := T.bes.modify id (fun b => { b with removed := true }) }

theorem ftBody_run (k id : Nat) (t : St) :
    (ftBody k id).run t =
      if (t.bes[id]!.hasLevel && decide (t.bes[id]!.progressO < 2)) = true then
        (ftAfter k t.bes[id]!).run (ftC t id t.bes[id]!.pos)
      else ((), t) := by
  show (ftBodyB k id t.bes[id]!).run t = _
  unfold ftBodyB
  by_cases h : (t.bes[id]!.hasLevel && decide (t.bes[id]!.progressO < 2)) = true
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]; rfl


theorem ftC_facts (t : St) (id : Nat) (x : Pos) (hmap : t.beMap x = some id) (hid : id < t.bes.size) :
    (ftC t id x).world = t.world ∧ (∀ q, (ftC t id x).beMap q = updFun t.beMap x none q) ∧
    (ftC t id x).bes.size = t.bes.size ∧ (∀ j, j ≠ id → (ftC t id x).bes[j]! = t.bes[j]!) ∧
    (ftC t id x).bes[id]! = { t.bes[id]! with progress := 2, progressO := 2, removed := true } := by
  obtain ⟨S1, hS1⟩ : ∃ S1 : St, S1 = { t with bes := t.bes.modify id (fun b => { b with progress := 2, progressO := 2 }) } := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : St, T = ((removeBlockEntity x).run S1).2 := ⟨_, rfl⟩
  have hdef : ftC t id x = { T with bes := T.bes.modify id (fun b => { b with removed := true }) } := by
    unfold ftC; rw [hT, hS1]
  have hm1 : S1.beMap x = some id := by rw [hS1]; exact hmap
  obtain ⟨r1, r2, r3, r4⟩ := X.removeBE_some x S1 id hm1
  rw [← hT] at r1 r2 r3 r4
  have hb1 : S1.bes = t.bes.modify id (fun b => { b with progress := 2, progressO := 2 }) := by rw [hS1]
  have hw1 : S1.world = t.world := by rw [hS1]
  have hmm : S1.beMap = t.beMap := by rw [hS1]
  rw [hdef]
  dsimp only
  have hb : T.bes = (t.bes.modify id (fun b => { b with progress := 2, progressO := 2 })).modify id (fun b => { b with removed := true }) := by
    rw [r2, hb1]
  refine ⟨r1.trans hw1, fun q => (r3 q).trans (by rw [hmm]), ?_, fun j hj => ?_, ?_⟩
  · rw [Array.size_modify, hb]; simp
  · rw [X.bes_modify_ne _ _ _ _ hj, hb, X.bes_modify_ne _ _ _ _ hj, X.bes_modify_ne _ _ _ _ hj]
  · have h1 : id < (t.bes.modify id (fun b => { b with progress := 2, progressO := 2 })).size := by simpa using hid
    have hT1 : id < T.bes.size := by rw [hb]; simpa using hid
    have e1 := X.bes_modify_self T.bes id (fun b => { b with removed := true }) hT1
    have e2 : T.bes[id]! = ({ (t.bes[id]!) with progress := 2, progressO := 2, removed := true } : BE) := by
      rw [hb, X.bes_modify_self _ _ _ h1, X.bes_modify_self _ _ _ hid]
    rw [e1, e2]


theorem beAt_of_live (t : St) (q : Pos) (id : Nat) (hm : t.beMap q = some id) (hl : t.bes[id]!.removed = false) :
    t.beAt q = some t.bes[id]! := by
  unfold St.beAt; rw [hm]; simp [hl]

theorem ftC_qy (t : St) (id : Nat) (x : Pos) (hGP : GP t) (hmap : t.beMap x = some id)
    (hlive : t.bes[id]!.removed = false) (hid : id < t.bes.size) :
    Qy x t (ftC t id x) ∧ (ftC t id x).beAt x = none ∧ (ftC t id x).world = t.world := by
  obtain ⟨fw, fm, fs, fo, fi⟩ := ftC_facts t id x hmap hid
  have hpos : t.bes[id]!.pos = x := hGP x _ (beAt_of_live t x id hmap hlive)
  have hnone : (ftC t id x).beAt x = none := by
    unfold St.beAt; rw [fm x]; simp [updFun]
  have hother : ∀ q, q ≠ x → (ftC t id x).beAt q = t.beAt q := by
    intro q hq
    unfold St.beAt
    rw [fm q]
    simp only [updFun, hq, if_false]
    cases hm : t.beMap q with
    | none => rfl
    | some j =>
      by_cases hj : j = id
      · subst hj
        exfalso
        have := hGP q _ (beAt_of_live t q j hm hlive)
        rw [hpos] at this; exact hq this.symm
      · simp only [fo j hj]
  refine ⟨⟨fun q => by rw [fw]; exact CR_refl _, hother, Or.inl hnone, ?_, ?_, ?_⟩, hnone, fw⟩
  · exact fs
  · intro q; rw [fm q]; by_cases hq : q = x
    · subst hq; exact Or.inl (by simp [updFun])
    · exact Or.inr (by simp [updFun, hq])
  · intro j hj
    by_cases hjj : j = id
    · subst hjj; rw [fi]
    · rw [fo j hjj]

end UM.Speed.Ret

namespace UM.Speed.Ret
open UM UM.Speed

theorem frame_chunkRest (m : Nat) (site : Site) (p : Pos) (st : BS) (fl : Nat) (old : BS) :
    Pres Frame (chunkRest m site p st fl old) := by
  have P := frameTickOK.toPrimOK
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := engP P m
  unfold chunkRest
  repeat' pres_step P

theorem frame_setBlockRest (m : Nat) (p : Pos) (st : BS) (fl : Nat) (lim : Int) (r : Option BS) :
    Pres Frame (setBlockRest m p st fl lim r) := by
  have P := frameTickOK.toPrimOK
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := engP P m
  unfold setBlockRest
  repeat' pres_step P

theorem frame_sb (n : Nat) (site : Site) (p : Pos) (st : BS) (fl : Nat) (lim : Int) (s : St) :
    Frame s ((setBlock n site p st fl lim).run s).2 :=
  (engP frameTickOK.toPrimOK n).1 site p st fl lim s

theorem frame_aar (n : Nat) (u : Upd) (s : St) : Frame s ((addAndRun n u).run s).2 :=
  (engP frameTickOK.toPrimOK n).2.2.2.2.2.2.2.2.2.1 u s

theorem frame_mb (n : Nat) (p : Pos) (dir : Dir) (sticky ext : Bool) (s : St) :
    Frame s ((moveBlocks n p dir sticky ext).run s).2 :=
  (engP frameTickOK.toPrimOK n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p dir sticky ext s

theorem frame_oos {a b : St} (h : Frame a b) (ha : a.oos.isSome = true) : b.oos.isSome = true := h.2.2 ha

theorem zeroTicks_cons_write (T : St) (x : Pos) (old st : BS) (fl lim : Nat) :
    zeroTicks { T with log := Change.write x old st Site.finalTickPlace :: T.log } = zeroTicks T + 1 := by
  unfold zeroTicks
  simp [List.filter_cons, Change.isZeroTick]

theorem sb_zero (k : Nat) (x : Pos) (st : BS) (fl : Nat) (lim : Int) (T : St) (hne : T.world x ≠ st) :
    ((setBlock k .finalTickPlace x st fl lim).run T).2.oos.isSome = true ∨
      zeroTicks T < zeroTicks ((setBlock k .finalTickPlace x st fl lim).run T).2 := by
  cases k with
  | zero =>
    left; rw [setBlock.eq_1]; exact outOfFuel_oos (α := Bool) T
  | succ k1 =>
  rw [setBlock_eq]
  cases k1 with
  | zero =>
    left
    rw [chunkSet.eq_1]
    show ((setBlockRest 0 x st fl lim none).run ((outOfFuel : M (Option BS)).run T).2).2.oos.isSome = true
    exact outOfFuel_oos (α := Option BS) T
  | succ m =>
    right
    have hn : ¬ (T.world x == st) = true := by simpa using hne
    obtain ⟨W, hW⟩ : ∃ W : St, W = ({ T with world := updFun T.world x st, log := Change.write x (T.world x) st Site.finalTickPlace :: T.log } : St) := ⟨_, rfl⟩
    have e1 : (chunkSet (m+1) Site.finalTickPlace x st fl).run T =
        (chunkRest m Site.finalTickPlace x st fl (T.world x)).run W := by
      rw [chunkSet_eqD]
      have e0 : ∀ (f : BS → M (Option BS)), ((getS x >>= f).run T) = (f (T.world x)).run T := fun f => rfl
      rw [e0, if_neg hn, hW]
      rfl
    have e : ((chunkSet (m+1) Site.finalTickPlace x st fl >>= fun r => setBlockRest (m+1) x st fl lim r).run T) =
        (setBlockRest (m+1) x st fl lim ((chunkRest m Site.finalTickPlace x st fl (T.world x)).run W).1).run
          ((chunkRest m Site.finalTickPlace x st fl (T.world x)).run W).2 := by
      show (setBlockRest (m+1) x st fl lim ((chunkSet (m+1) Site.finalTickPlace x st fl).run T).1).run
          ((chunkSet (m+1) Site.finalTickPlace x st fl).run T).2 = _
      rw [e1]
    rw [e]
    have f1 := frame_chunkRest m Site.finalTickPlace x st fl (T.world x) W
    have f2 := frame_setBlockRest (m+1) x st fl lim ((chunkRest m Site.finalTickPlace x st fl (T.world x)).run W).1
      ((chunkRest m Site.finalTickPlace x st fl (T.world x)).run W).2
    have z1 := zeroTicks_mono f1.1
    have z2 := zeroTicks_mono f2.1
    have z0 : zeroTicks W = zeroTicks T + 1 := by rw [hW]; exact zeroTicks_cons_write T x _ st fl 0
    omega

end UM.Speed.Ret

namespace UM.Speed.Ret
open UM UM.Speed

def Fin (x : Pos) (a b : St) : Prop :=
  (∀ q, q ≠ x → CR (a.world q) (b.world q) ∧ a.beAt q = b.beAt q) ∧ b.world x = .air ∧ b.beAt x = none ∧ Rm a b

theorem CR_air_l {y : BS} (h : CR .air y) : y = .air := by
  rcases h with h | ⟨e, c⟩ | ⟨_, h⟩
  · exact h.symm
  · simp [BS.btype] at e c
  · exact h

theorem fin_of {t S s1 Sc : St} (x : Pos) (hq : Qy x t S) (hSx : S.beAt x = none) (hS : S.world = t.world)
    (hW : X.Wst x BS.air S s1) (hQ : X.Qx s1 Sc) : Fin x t Sc := by
  obtain ⟨w1, b1, m1, -⟩ := hW
  have hb : ∀ q, s1.beAt q = S.beAt q := by
    intro q; unfold St.beAt; rw [b1, m1]
  refine ⟨fun q hqx => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have := hQ.1.2.2 q
    rw [w1, hS] at this
    simpa [updFun, hqx] using this
  · rw [hQ.1.2.1 q, hb q, hq.2.1 q hqx]
  · have := hQ.1.2.2 x
    rw [w1] at this
    simp [updFun] at this
    exact CR_air_l this
  · rw [hQ.1.2.1 x, hb x, hSx]
  · exact hq.2.2.2.trans (by
      refine Rm.trans ⟨by rw [b1], fun q => Or.inr (by rw [m1]), fun id _ => by rw [b1]⟩ (qx_rm hQ))

theorem ftAfter_mv (k : Nat) (be : BE) (S : St) (sg : Bool) (fg : Dir) (h : S.world be.pos = .moving sg fg) :
    (ftAfter k be).run S = (ftMid k be).run S := by
  unfold ftAfter
  show (match S.world be.pos with | .moving .. => ftMid k be | _ => pure ()).run S = _
  rw [h]

theorem ftAfter_nm (k : Nat) (be : BE) (S : St) (h : (S.world be.pos).isMoving = false) :
    (ftAfter k be).run S = ((), S) := by
  unfold ftAfter
  show (match S.world be.pos with | .moving .. => ftMid k be | _ => pure ()).run S = _
  cases hh : S.world be.pos with
  | moving a b => rw [hh] at h; simp [BS.isMoving] at h
  | _ => rfl

theorem ftC_log (t : St) (id : Nat) (x : Pos) : (ftC t id x).log = t.log := by
  unfold ftC
  have := q_removeBlockEntity x { t with bes := t.bes.modify id (fun b => { b with progress := 2, progressO := 2 }) }
  exact this.2.1


theorem ft_spec (k : Nat) (t : St) (id : Nat) (x : Pos) (hgs : GS t) (hmap : t.beMap x = some id)
    (hlive : t.bes[id]!.removed = false) :
    ((beFinalTick (k+1) id).run t).2.oos.isSome = true ∨
      zeroTicks t < zeroTicks ((beFinalTick (k+1) id).run t).2 ∨
      ((beFinalTick (k+1) id).run t).2 = t ∨ Fin x t ((beFinalTick (k+1) id).run t).2 := by
  have hid : id < t.bes.size := hgs.sz x id hmap
  have hbeAt := beAt_of_live t x id hmap hlive
  have hpos : t.bes[id]!.pos = x := hgs.gp x _ hbeAt
  have hmv : t.bes[id]!.moved.isMoving = false := hgs.mo id hid
  have hwx : (t.world x).isMoving = true := hgs.gm x (by rw [hbeAt]; simp)
  rw [ft_eq, ftBody_run]
  by_cases hc : ¬ (t.bes[id]!.hasLevel && decide (t.bes[id]!.progressO < 2)) = true
  · rw [if_neg hc]; right; right; left; rfl
  have hc' : (t.bes[id]!.hasLevel && decide (t.bes[id]!.progressO < 2)) = true := by simpa using hc
  rw [if_pos hc', hpos]
  obtain ⟨hq, hSx, hSw⟩ := ftC_qy t id x hgs.gp hmap hlive hid
  generalize hS : ftC t id x = S at hq hSx hSw
  have hSlog : S.log = t.log := by rw [← hS]; exact ftC_log t id x
  have hSm : S.beMap x = none := by
    have := (ftC_facts t id x hmap hid).2.1 x
    rw [hS] at this; rw [this]; simp [updFun]
  obtain ⟨sg, fg, hmvx⟩ : ∃ sg fg, S.world x = BS.moving sg fg := by
    have : (S.world x).isMoving = true := by rw [hSw]; exact hwx
    cases h : S.world x <;> simp_all [BS.isMoving]
  have hbepos : (t.bes[id]!).pos = x := hpos
  rw [ftAfter_mv k _ S sg fg (by rw [hbepos]; exact hmvx)]
  unfold ftMid
  by_cases hsrc : t.bes[id]!.source = true
  · rw [if_pos hsrc]
    unfold ftJp
    rw [hbepos]
    simp only [hsrc, if_true]
    have hP : (S.world x).isMoving = true ∧ S.beMap x = none := ⟨by rw [hmvx]; rfl, hSm⟩
    have hFr := frame_aar k (Upd.simple x BS.air.btype)
      ((setBlock k Site.finalTick x BS.air 3 512).run S).2
    rcases X.setBlock_land k Site.finalTick x BS.air 3 512 rfl S hP with hl | ⟨s1, hW, hQ⟩
    · left
      exact frame_oos hFr hl
    · right; right; right
      have hQ2 := (X.SQ.all k).addAndRun (Upd.simple x BS.air.btype)
        ((setBlock k Site.finalTick x BS.air 3 512).run S).2 trivial
      exact fin_of x hq hSx hSw hW (hQ.trans hQ2)
  · rw [if_neg hsrc]
    have hsrc' : t.bes[id]!.source = false := by simpa using hsrc
    unfold ftJp
    rw [hbepos]
    simp only [hsrc', Bool.false_eq_true, if_false]
    obtain ⟨u1, u2, u3, u4, u5⟩ := X.ufns_spec t.bes[id]!.moved x S
    generalize hR : (updateFromNeighbourShapes t.bes[id]!.moved x).run S = R at u1 u2 u3 u4 u5
    obtain ⟨ns, S3⟩ := R
    dsimp only at u1 u2 u3 u4 u5 ⊢
    have hnm : ns.isMoving = false := by rw [← CR_isMoving u1]; exact hmv
    have hne : S3.world x ≠ ns := by
      intro h
      have : (S3.world x).isMoving = true := by rw [u2, hSw]; exact hwx
      rw [h, hnm] at this; cases this
    have hfs : Frame S S3 := by
      have := pres_updateFromNeighbourShapes frameTickOK.toPrimOK t.bes[id]!.moved x S
      rw [hR] at this; exact this
    have z1 := zeroTicks_mono hfs.1
    have hFr := frame_aar k (Upd.simple x ns.btype)
      ((setBlock k Site.finalTickPlace x ns 3 512).run S3).2
    have z3 := zeroTicks_mono hFr.1
    have hres : ((do let ns ← updateFromNeighbourShapes t.bes[id]!.moved x
                     discard (setBlock k Site.finalTickPlace x ns 3 512)
                     addAndRun k (Upd.simple x ns.btype) : M Unit).run S).2 =
        ((addAndRun k (Upd.simple x ns.btype)).run ((setBlock k Site.finalTickPlace x ns 3 512).run S3).2).2 := by
      rw [X.bindA', hR]
      dsimp only
      rw [X.bindA']
      rfl
    rw [hres]
    rcases sb_zero k x ns 3 512 S3 hne with hl | hz
    · left; exact frame_oos hFr hl
    · right; left
      have : zeroTicks S = zeroTicks t := by unfold zeroTicks; rw [hSlog]
      omega

end UM.Speed.Ret

/-! ## (from P2RetSB) -/
namespace UM.Speed.Ret
open UM UM.Speed

/-- removing the block entity at `c`: only the entry at `c` disappears. -/
theorem rbe_qy (V : St) (c : Pos) (hgp : GP V) (hsz : Sz V) :
    let V' := ((removeBlockEntity c).run V).2
    V'.world = V.world ∧ (∀ q, q ≠ c → V'.beAt q = V.beAt q) ∧ V'.beAt c = none ∧ Rm V V' := by
  intro V'
  cases hm : V.beMap c with
  | none =>
    obtain ⟨r1, r2, r3, r4⟩ := X.removeBE_none c V hm
    have hb : ∀ q, V'.beAt q = V.beAt q := by
      intro q; unfold St.beAt; rw [r2, r3]
    refine ⟨r1, fun q _ => hb q, ?_, ⟨by rw [r2], fun q => Or.inr (by rw [r3]), fun id _ => by rw [r2]⟩⟩
    rw [hb c]; unfold St.beAt; rw [hm]
  | some id =>
    obtain ⟨r1, r2, r3, r4⟩ := X.removeBE_some c V id hm
    have hid : id < V.bes.size := hsz c id hm
    have hnone : V'.beAt c = none := by unfold St.beAt; rw [r3 c]; simp [updFun]
    have hfo : ∀ j, j ≠ id → V'.bes[j]! = V.bes[j]! := by
      intro j hj; rw [r2]; exact X.bes_modify_ne _ _ _ _ hj
    have hfi : V'.bes[id]! = { V.bes[id]! with removed := true } := by
      rw [r2]; exact X.bes_modify_self _ _ _ hid
    refine ⟨r1, fun q hq => ?_, hnone, ⟨by rw [r2]; simp, fun q => ?_, fun j hj => ?_⟩⟩
    · unfold St.beAt
      rw [r3 q]
      simp only [updFun, hq, if_false]
      cases hq' : V.beMap q with
      | none => rfl
      | some j =>
        by_cases hj : j = id
        · subst hj
          by_cases hr : V.bes[j]!.removed = true
          · have e1 : V.beAt q = none := by unfold St.beAt; rw [hq']; simp [hr]
            simp [hr, hfi]
          · have hr' : V.bes[j]!.removed = false := by simpa using hr
            exfalso
            have h1 := hgp q _ (beAt_of_live V q j hq' hr')
            have h2 := hgp c _ (beAt_of_live V c j hm hr')
            rw [h1] at h2; exact hq h2
        · simp only [hfo j hj]
    · rw [r3 q]; by_cases hq : q = c
      · subst hq; exact Or.inl (by simp [updFun])
      · exact Or.inr (by simp [updFun, hq])
    · by_cases hjj : j = id
      · subst hjj; rw [hfi]
      · rw [hfo j hjj]

/-- the world-blind part of `GS`. -/
structure GQ (t : St) : Prop where
  gp : GP t
  sz : Sz t
  mo : MO t

theorem GS.gq {t : St} (h : GS t) : GQ t := ⟨h.gp, h.sz, h.mo⟩

theorem Qy.gq {c : Pos} {a b : St} (h : Qy c a b) (ha : GQ a) : GQ b := by
  refine ⟨?_, h.2.2.2.sz ha.sz, h.2.2.2.mo ha.mo⟩
  intro q be hq
  by_cases hqc : q = c
  · subst hqc
    rcases h.2.2.1 with h' | h'
    · rw [h'] at hq; cases hq
    · rw [h'] at hq; exact ha.gp q be hq
  · rw [h.2.1 q hqc] at hq; exact ha.gp q be hq

/-- `Qy` followed by a strict clearing of the entry at `c`. -/
def Qz (c : Pos) (a b : St) : Prop := Qy c a b ∧ b.beAt c = none

theorem Qy.refl' (c : Pos) (a : St) : Qy c a a := ⟨fun _ => CR_refl _, fun _ _ => rfl, Or.inr rfl, Rm.refl a⟩

/-- Hoare-style judgement: a computation that is `Qz`-below its start (for states with `GQ`). -/
def Sz1 {α} (c : Pos) (P : St → Prop) (m : M α) : Prop := ∀ s, P s → GQ s → Qz c s (m.run s).2

theorem Sz1_bind_Qy {α β} {c : Pos} {P : St → Prop} {m : M α} {f : α → M β} (K : α → St → St → Prop)
    (hm : ∀ s, P s → GQ s → Qy c s (m.run s).2 ∧ K (m.run s).1 s (m.run s).2)
    (hf : ∀ x, Sz1 c (fun s1 => ∃ s, P s ∧ GQ s ∧ Qy c s s1 ∧ K x s s1) (f x)) : Sz1 c P (m >>= f) := by
  intro s hp hg
  obtain ⟨h1, h2⟩ := hm s hp hg
  have := hf (m.run s).1 (m.run s).2 ⟨s, hp, hg, h1, h2⟩ (h1.gq hg)
  exact ⟨h1.trans this.1, this.2⟩

theorem Sz1_rbe {β} {c : Pos} {P : St → Prop} {K : M β} (hK : X.Sq (fun _ => True) K) :
    Sz1 c P (removeBlockEntity c >>= fun _ => K) := by
  intro s hp hg
  obtain ⟨w, hb, hn, hr⟩ := rbe_qy s c hg.gp hg.sz
  have hq1 : Qy c s ((removeBlockEntity c).run s).2 := ⟨fun q => by rw [w]; exact CR_refl _, hb, Or.inl hn, hr⟩
  have hq2 := hK ((removeBlockEntity c).run s).2 trivial
  have hq3 : Qy c ((removeBlockEntity c).run s).2 (K.run ((removeBlockEntity c).run s).2).2 := Qy.of_Qx c hq2
  refine ⟨hq1.trans hq3, ?_⟩
  show (K.run ((removeBlockEntity c).run s).2).2.beAt c = none
  rw [hq2.1.2.1 c]; exact hn

theorem getBE_run_some (c : Pos) (s : St) (id : Nat) (h : ((getBE c).run s).1 = some id) :
    s.beMap c = some id ∧ s.bes[id]!.removed = false ∧ ((getBE c).run s).2 = s := by
  unfold getBE at h ⊢
  rw [X.getA'] at h ⊢
  cases hm : s.beMap c with
  | none => simp [hm] at h
  | some j =>
    simp only [hm] at h ⊢
    by_cases hr : s.bes[j]!.removed = true
    · simp [hr] at h
    · have hr' : s.bes[j]!.removed = false := by simpa using hr
      simp only [hr', Bool.false_eq_true, if_false] at h ⊢
      have h' : some j = some id := h
      have : j = id := Option.some.inj h'
      subst this
      exact ⟨rfl, hr', rfl⟩


theorem ft_nm_qy (m id : Nat) (c : Pos) (s : St) (hgq : GQ s) (hmap : s.beMap c = some id)
    (hlive : s.bes[id]!.removed = false) (hnm : (s.world c).isMoving = false) :
    Qy c s ((beFinalTick m id).run s).2 := by
  cases m with
  | zero =>
    rw [beFinalTick.eq_1]
    exact Qy.of_Qx c (X.Sq_outOfFuel s trivial)
  | succ k =>
    have hid : id < s.bes.size := hgq.sz c id hmap
    have hpos : s.bes[id]!.pos = c := hgq.gp c _ (beAt_of_live s c id hmap hlive)
    rw [ft_eq, ftBody_run]
    by_cases hc : (s.bes[id]!.hasLevel && decide (s.bes[id]!.progressO < 2)) = true
    · rw [if_pos hc, hpos]
      obtain ⟨hq, hSx, hSw⟩ := ftC_qy s id c hgq.gp hmap hlive hid
      rw [ftAfter_nm k _ (ftC s id c) (by rw [hpos, hSw]; exact hnm)]
      exact hq
    · rw [if_neg hc]
      exact Qy.refl' c s


def SqWz {α} (c : Pos) (st : BS) (P : St → Prop) (m : M α) : Prop :=
  ∀ s, P s → ∃ s1, X.Wst c st s s1 ∧ Qz c s1 (m.run s).2

theorem SqWz_getS {α} {c st P} (q : Pos) {f : BS → M α}
    (hf : ∀ x, SqWz c st (fun s => P s ∧ s.world q = x) (f x)) : SqWz c st P (getS q >>= f) :=
  fun s hs => hf _ s ⟨hs, rfl⟩

theorem SqWz_ctx {α} {c st P} {m : M α} (F : Prop) (hF : ∀ s, P s → F) (h : F → SqWz c st P m) : SqWz c st P m :=
  fun s hs => h (hF s hs) s hs

theorem SqWz_ite_neg {α} {c st P} {d : Prop} [Decidable d] {m1 m2 : M α} (hd : ¬ d) (h : SqWz c st P m2) :
    SqWz c st P (if d then m1 else m2) := by
  intro s hs; simp only [hd, ite_false]; exact h s hs

theorem gq_of_wst {c st} {a b : St} (h : X.Wst c st a b) (ha : GQ a) : GQ b := by
  obtain ⟨-, h1, h2, -⟩ := h
  have hb : ∀ q, b.beAt q = a.beAt q := by intro q; unfold St.beAt; rw [h1, h2]
  refine ⟨fun q be hq => ha.gp q be (by rw [← hb q]; exact hq), fun q id hq => ?_, fun id hid => ?_⟩
  · rw [h2] at hq; rw [h1]; exact ha.sz q id hq
  · rw [h1] at hid ⊢; exact ha.mo id hid

theorem SqWz_write {α} {c st P} (hP : ∀ s, P s → GQ s) (site : Site) (old : BS) {f : Unit → M α}
    (hf : Sz1 c (fun s1 => ∃ s, P s ∧ X.Wst c st s s1) (f ())) : SqWz c st P (writeCell site c old st >>= f) := by
  intro s hs
  have w : X.Wst c st s ((writeCell site c old st).run s).2 := ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨_, w, hf _ ⟨s, hs, w⟩ (gq_of_wst w (hP s hs))⟩


theorem chunkSet_mvz (m : Nat) (site : Site) (p : Pos) (fl : Nat) (hfl : bit fl 256 = false) :
    SqWz p BS.air (fun s => GQ s ∧ (s.world p).isMoving = true) (chunkSet (m+1) site p BS.air fl) := by
  have ih := X.SQ.all m
  have hst : BS.air.isMoving = false := rfl
  have hbs := X.hasBE_of_nm hst
  unfold chunkSet
  refine SqWz_getS p fun old => ?_
  refine SqWz_ctx (old.isMoving = true) (fun s hs => hs.2 ▸ hs.1.2) fun hm => ?_
  have hne : ¬ (old == BS.air) = true := by
    intro h
    have : old = BS.air := by simpa using h
    rw [this] at hm; cases hm
  refine SqWz_ite_neg hne ?_
  refine SqWz_write (fun s hs => hs.1.1) _ _ ?_
  dsimp only
  have hc : (old.btype != BS.air.btype && old.hasBE) = true := by
    have o1 : old.btype = .moving := (isMoving_btype old).1 hm
    have o2 : old.hasBE = true := by cases old <;> simp_all [BS.isMoving, BS.hasBE]
    rw [o1, o2]
    decide
  have hG := X.chunkG ih p BS.air old fl
  have hT : X.Sq0 (if (old.btype != BS.air.btype && (bit fl 1 || bit fl 64)) = true then
      (affectRemoval m old p (bit fl 64) >>= fun _ => getS p >>= fun y => if (y.btype != BS.air.btype) = true then pure none else
        if (!bit fl 512) = true then (UM.onPlace m BS.air p old (bit fl 64) >>= fun _ => getS p >>= fun _ => pure (some old))
        else (getS p >>= fun _ => pure (some old)))
      else (getS p >>= fun y => if (y.btype != BS.air.btype) = true then pure none else
        if (!bit fl 512) = true then (UM.onPlace m BS.air p old (bit fl 64) >>= fun _ => getS p >>= fun _ => pure (some old))
        else (getS p >>= fun _ => pure (some old)))) := by
    split
    · exact X.Sq0_bind (ih.affectRemoval _ _ _) fun _ => hG
    · exact hG
  simp only [hc, hbs, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hfl' : (!bit fl 256) = true := by simp [hfl]
  rw [if_pos hfl']
  refine Sz1_bind_Qy (K := fun r s s1 => ∀ id, r = some id → s.beMap p = some id ∧ s.bes[id]!.removed = false ∧ s1 = s) ?_ ?_
  · intro s hp hg
    refine ⟨Qy.of_Qx p (X.Sq_getBE p s trivial), fun id hid => ?_⟩
    obtain ⟨a1, a2, a3⟩ := getBE_run_some p s id hid
    exact ⟨a1, a2, a3⟩
  · intro r
    cases r with
    | none =>
      dsimp only
      exact Sz1_rbe (X.Sq_true hT)
    | some id =>
      dsimp only
      refine Sz1_bind_Qy (K := fun _ _ _ => True) ?_ ?_
      · intro s1 hp hg
        obtain ⟨s, ⟨s0, ⟨⟨-, -⟩, hw⟩, hwst⟩, hgs, hq, hk⟩ := hp
        obtain ⟨k1, k2, k3⟩ := hk id rfl
        have hnm : (s.world p).isMoving = false := by rw [hwst.1]; simp [updFun]; rfl
        subst k3
        exact ⟨ft_nm_qy m id p s1 hg k1 k2 hnm, trivial⟩
      · intro _
        exact Sz1_rbe (X.Sq_true hT)



theorem fin_of2 {c : Pos} {t s1 t' : St} (hW : X.Wst c BS.air t s1) (hz : Qz c s1 t') : Fin c t t' := by
  obtain ⟨w1, b1, m1, -⟩ := hW
  have hb : ∀ q, s1.beAt q = t.beAt q := by intro q; unfold St.beAt; rw [b1, m1]
  refine ⟨fun q hq => ⟨?_, ?_⟩, ?_, hz.2, ?_⟩
  · have := hz.1.1 q
    rw [w1] at this
    simpa [updFun, hq] using this
  · rw [← hb q]; exact (hz.1.2.1 q hq).symm
  · have := hz.1.1 c
    rw [w1] at this
    simp [updFun] at this
    exact CR_air_l this
  · exact Rm.trans ⟨by rw [b1], fun q => Or.inr (by rw [m1]), fun id _ => by rw [b1]⟩ hz.1.2.2.2

theorem sb_air (n : Nat) (site : Site) (c : Pos) (t : St) (hgs : GS t) :
    ((setBlock n site c .air 3 512).run t).2.oos.isSome = true ∨
      Fin c t ((setBlock n site c .air 3 512).run t).2 := by
  cases n with
  | zero =>
    left; rw [setBlock.eq_1]; exact outOfFuel_oos (α := Bool) t
  | succ k1 =>
  cases k1 with
  | zero =>
    left
    rw [setBlock_eq, chunkSet.eq_1]
    show ((setBlockRest 0 c .air 3 512 none).run ((outOfFuel : M (Option BS)).run t).2).2.oos.isSome = true
    exact outOfFuel_oos (α := Option BS) t
  | succ m =>
    by_cases hmv : (t.world c).isMoving = true
    · right
      obtain ⟨s1, hW, hz⟩ := chunkSet_mvz m site c 3 (by decide) t ⟨hgs.gq, hmv⟩
      rw [setBlock_eq]
      have hr := X.setBlockRest_sqX (m+1) (X.SQ.all _) c .air 3 512 ((chunkSet (m+1) site c .air 3).run t).1
        ((chunkSet (m+1) site c .air 3).run t).2 trivial
      refine fin_of2 hW ⟨(hz.1.trans (Qy.of_Qx c hr)), ?_⟩
      show (((setBlockRest (m+1) c .air 3 512 ((chunkSet (m+1) site c .air 3).run t).1).run
        ((chunkSet (m+1) site c .air 3).run t).2).2).beAt c = none
      rw [hr.1.2.1 c]; exact hz.2
    · have hnm : (t.world c).isMoving = false := by simpa using hmv
      have hbn : t.beAt c = none := by
        cases h : t.beAt c with
        | none => rfl
        | some b => exact absurd (hgs.gm c (by rw [h]; simp)) hmv
      rcases X.setBlock_specX (m+2) site c .air 3 512 t (X.hasBE_of_nm hnm) (fun h => by cases h) with h | h
      · left; exact h
      · right
        exact fin_of (S := t) (s1 := wr t c .air) c (Qy.refl' c t) hbn rfl ⟨rfl, rfl, rfl, rfl⟩ h

end UM.Speed.Ret

/-! ## (from P2RetR2) -/
namespace UM.Speed.Ret
open UM UM.Speed

theorem hasBE_false_nm {b : BS} (h : b.hasBE = false) : b.isMoving = false := by
  cases b <;> simp_all [BS.hasBE, BS.isMoving]

theorem gs_wr {t t2 : St} {p : Pos} {st : BS} (hgs : GS t) (hbn : t.beAt p = none)
    (hQ : X.Qx (wr t p st) t2) : GS t2 ∧ ∀ q, q ≠ p → CR (t.world q) (t2.world q) ∧ t.beAt q = t2.beAt q := by
  have hb : ∀ q, t2.beAt q = t.beAt q := fun q => hQ.1.2.1 q
  have hcr : ∀ q, q ≠ p → CR (t.world q) (t2.world q) := by
    intro q hq
    have := hQ.1.2.2 q
    simpa [wr, updFun, hq] using this
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun q hq => ⟨hcr q hq, (hb q).symm⟩⟩
  · intro q be hq; rw [hb q] at hq; exact hgs.gp q be hq
  · intro q hq
    rw [hb q] at hq
    have h1 := hgs.gm q hq
    by_cases hqp : q = p
    · subst hqp; rw [hbn] at hq; exact absurd rfl hq
    · rw [← CR_isMoving (hcr q hqp)]; exact h1
  · have hr := qx_rm hQ
    exact hr.sz (hgs.sz) |> fun h => (by
      intro q id hq
      have := h q id hq
      exact this)
  · have hr := qx_rm hQ
    exact hr.mo hgs.mo


theorem r2_spec (n : Nat) (sticky : Bool) (dir : Dir) (p : Pos) (b1 : Nat) (t1 : St) (hgs : GS t1)
    (hb : (t1.world p).hasBE = false) :
    let mp := BS.moving sticky dir
    let mv := BS.piston sticky (Dir.from3d (b1 &&& 7)) false
    let t2 := ((setBlock n .pistonToMoving p mp 276 512).run t1).2
    let t3 := ((newBE p mp mv dir false true >>= fun id => setBlockEntity id).run t2).2
    t2.oos.isSome = true ∨ (GS t3 ∧ t3.world = t2.world ∧ t3.world p = mp ∧
      (∀ q, q ≠ p → CR (t1.world q) (t3.world q) ∧ t1.beAt q = t3.beAt q) ∧
      t3.beAt p = some (newB p sticky dir mv dir false true)) := by
  intro mp mv t2 t3
  have hnm : (t1.world p).isMoving = false := hasBE_false_nm hb
  have hbn : t1.beAt p = none := by
    cases h : t1.beAt p with
    | none => rfl
    | some _ => exact absurd (hgs.gm p (by simp [h])) (by simp [hnm])
  rcases X.setBlock_specX n .pistonToMoving p mp 276 512 t1 hb (fun _ => hbn) with h | h
  · left; exact h
  right
  obtain ⟨hgs2, hcr2⟩ := gs_wr hgs hbn h
  have hw2 : t2.world p = mp := by
    have := h.1.2.2 p
    have h1 : (wr t1 p mp).world p = mp := by simp [wr, updFun]
    rw [h1] at this
    exact (X.CR_from_moving this rfl)
  have hwr : wr t2 p mp = t2 := by
    unfold wr
    have : updFun t2.world p mp = t2.world := by
      funext q; by_cases hq : q = p
      · subst hq; simp [updFun, hw2]
      · simp [updFun, hq]
    rw [this]
  have hok : BeOK t2 := ⟨fun q id hq => hgs2.sz q id hq, fun q id hq hr => by
    have := hgs2.gp q _ (beAt_of_live t2 q id hq hr); exact this⟩
  have e : ((addBE p mp mv dir false true).run t2).2 = t3 := by
    show ((newBE p mp mv dir false true >>= fun id => setBlockEntity id).run (wr t2 p mp)).2 = _
    rw [hwr]
  obtain ⟨hw3, hok3, hbp, hbo⟩ := addBE_view p sticky dir mv dir false true t2 hok t3 e
  obtain ⟨sw, sm, ssz, snew, sold⟩ := addBE_spec p sticky dir mv dir false true t2 hok
  rw [e] at sw sm ssz snew sold
  have hw3' : t3.world = t2.world := by
    rw [hw3]; funext q; by_cases hq : q = p
    · subst hq; simp [updFun, hw2]; rfl
    · simp [updFun, hq]
  have hw3p : t3.world p = mp := by rw [hw3', hw2]
  refine ⟨⟨?_, ?_, hok3.1, ?_⟩, hw3', hw3p, fun q hq => ⟨?_, ?_⟩, hbp⟩
  · intro q be hq
    by_cases hqp : q = p
    · subst hqp; rw [hbp] at hq; cases hq; rfl
    · rw [hbo q hqp] at hq; exact hgs2.gp q be hq
  · intro q hq
    by_cases hqp : q = p
    · subst hqp; rw [hw3p]; rfl
    · rw [hbo q hqp] at hq; rw [hw3']; exact hgs2.gm q hq
  · intro i hi
    rw [ssz] at hi
    by_cases hlt : i < t2.bes.size
    · rw [sold i hlt]
      have := hgs2.mo i hlt
      split <;> simpa using this
    · have : i = t2.bes.size := by omega
      subst this
      rw [snew]
      simp [newB, nbe', mv, BS.isMoving]
  · rw [hw3']; exact hcr2 q hq |>.1
  · rw [hbo q hq]; exact (hcr2 q hq).2

end UM.Speed.Ret

/-! ## (from P2RetPre) -/
namespace UM.Speed.Ret
open UM UM.Speed

/-- cell-wise relation to the start: quiet, or emptied (cell `p` excepted). -/
def Rl (p : Pos) (a b : St) : Prop :=
  ∀ q, q ≠ p → (CR (a.world q) (b.world q) ∧ a.beAt q = b.beAt q) ∨ (b.world q = .air ∧ b.beAt q = none)

theorem Rl.trans {p : Pos} {a b c : St} (h1 : Rl p a b) (h2 : Rl p b c) : Rl p a c := by
  intro q hq
  rcases h1 q hq with ⟨c1, e1⟩ | ⟨w1, n1⟩
  · rcases h2 q hq with ⟨c2, e2⟩ | ⟨w2, n2⟩
    · exact Or.inl ⟨CR_trans c1 c2, e1.trans e2⟩
    · exact Or.inr ⟨w2, n2⟩
  · rcases h2 q hq with ⟨c2, e2⟩ | ⟨w2, n2⟩
    · refine Or.inr ⟨?_, ?_⟩
      · rw [w1] at c2; exact CR_air_l c2
      · rw [← e2]; exact n1
    · exact Or.inr ⟨w2, n2⟩

theorem Rl.of_qx (p : Pos) {a b : St} (h : X.Qx a b) : Rl p a b :=
  fun q _ => Or.inl ⟨h.1.2.2 q, (h.1.2.1 q).symm⟩

theorem Rl.of_fin {p x : Pos} {a b : St} (hx : x ≠ p) (h : Fin x a b) : Rl p a b := by
  intro q hq
  by_cases hqx : q = x
  · subst hqx; exact Or.inr ⟨h.2.1, h.2.2.1⟩
  · exact Or.inl (h.1 q hqx)

theorem Fin.gs {x : Pos} {a b : St} (h : Fin x a b) (ha : GS a) : GS b := by
  refine ⟨?_, ?_, h.2.2.2.sz ha.sz, h.2.2.2.mo ha.mo⟩
  · intro q be hq
    by_cases hqx : q = x
    · subst hqx; rw [h.2.2.1] at hq; cases hq
    · rw [← (h.1 q hqx).2] at hq; exact ha.gp q be hq
  · intro q hq
    by_cases hqx : q = x
    · subst hqx; exact absurd h.2.2.1 hq
    · rw [← (h.1 q hqx).2] at hq
      rw [← CR_isMoving (h.1 q hqx).1]; exact ha.gm q hq

theorem cr_piston_hasBE {sticky : Bool} {d : Dir} {e : Bool} {y : BS} (h : CR (BS.piston sticky d e) y) :
    y.hasBE = false := by
  rcases h with rfl | ⟨e1, c⟩ | ⟨-, rfl⟩
  · rfl
  · cases sticky <;> simp [BS.btype] at e1 c <;> rcases c with c | c | c | c <;> rw [c] at e1 <;> simp at e1
  · rfl

theorem r1_spec (n : Nat) (dir : Dir) (p : Pos) (s : St) (hgs : GS s) :
    let t1 := ((retA n dir p).run s).2
    t1.oos.isSome = true ∨ zeroTicks s < zeroTicks t1 ∨ X.Qx s t1 ∨ Fin (p.rel dir) s t1 := by
  intro t1
  have e : t1 = ((match ((getBE (p.rel dir)).run s).1 with
        | some id => beFinalTick n id
        | none => pure () : M Unit).run ((getBE (p.rel dir)).run s).2).2 := rfl
  rw [e]
  obtain ⟨o, s', hG⟩ : ∃ o s', (getBE (p.rel dir)).run s = (o, s') := ⟨_, _, rfl⟩
  rw [hG]
  cases o with
  | none =>
    right; right; left
    have := X.Sq_getBE (p.rel dir) s trivial
    rw [hG] at this
    exact this
  | some id =>
    have hs := getBE_run_some (p.rel dir) s id (by rw [hG])
    rw [hG] at hs
    obtain ⟨hm, hl, hs'⟩ := hs
    rw [hs']
    cases n with
    | zero =>
      left
      show ((beFinalTick 0 id).run s).2.oos.isSome = true
      rw [beFinalTick.eq_1]; exact outOfFuel_oos (α := Unit) s
    | succ k =>
      rcases ft_spec k s id (p.rel dir) hgs hm hl with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · right; right; left; rw [h]; exact X.Qx.refl s
      · exact Or.inr (Or.inr (Or.inr h))


structure Pre (sticky : Bool) (dir : Dir) (p : Pos) (s t : St) : Prop where
  gs : GS t
  rl : Rl p s t
  kp : ∀ q, q ≠ p → q ≠ p.rel dir → CR (s.world q) (t.world q) ∧ s.beAt q = t.beAt q
  wp : t.world p = .moving sticky dir
  bp : ∃ be, t.beAt p = some be ∧ be.progress = 0 ∧ realBS be.moved = true

theorem rel_ne_self' (p : Pos) (d : Dir) : p.rel d ≠ p := by
  intro h
  have := rel_ne_self p d 1 (by decide)
  exact this (by simpa [Pos.rel] using h)

theorem prefix_spec (n : Nat) (sticky : Bool) (dir : Dir) (e : Bool) (p : Pos) (b1 : Nat) (s : St)
    (hgs : GS s) (hst : s.world p = BS.piston sticky dir e) :
    let t1 := ((retA n dir p).run s).2
    let t2 := ((retP2a n sticky dir p).run t1).2
    let t3 := ((retP2b sticky dir p b1).run t2).2
    let t4 := ((retP3 n sticky dir p).run t3).2
    (t1.oos.isSome = true ∨ zeroTicks s < zeroTicks t1) ∨ t2.oos.isSome = true ∨ Pre sticky dir p s t4 := by
  intro t1 t2 t3 t4
  have hcp : p.rel dir ≠ p := rel_ne_self' p dir
  have h1 : (t1.oos.isSome = true ∨ zeroTicks s < zeroTicks t1) ∨
      (GS t1 ∧ Rl p s t1 ∧ (∀ q, q ≠ p → q ≠ p.rel dir → CR (s.world q) (t1.world q) ∧ s.beAt q = t1.beAt q) ∧
        CR (s.world p) (t1.world p)) := by
    rcases r1_spec n dir p s hgs with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · right
      refine ⟨(Qy.of_Qx (p.rel dir) h).gs hgs, Rl.of_qx p h, fun q _ _ => ⟨h.1.2.2 q, (h.1.2.1 q).symm⟩, h.1.2.2 p⟩
    · right
      exact ⟨h.gs hgs, Rl.of_fin hcp h, fun q _ hq => h.1 q hq, (h.1 p (Ne.symm hcp |> fun h' => by exact fun hh => hcp hh.symm)).1⟩
  rcases h1 with h1 | ⟨hgs1, hrl1, hk1, hcr1⟩
  · exact Or.inl h1
  have hb : (t1.world p).hasBE = false := by rw [hst] at hcr1; exact cr_piston_hasBE hcr1
  have hr2 : t2.oos.isSome = true ∨ (GS t3 ∧ t3.world = t2.world ∧ t3.world p = BS.moving sticky dir ∧
      (∀ q, q ≠ p → CR (t1.world q) (t3.world q) ∧ t1.beAt q = t3.beAt q) ∧
      t3.beAt p = some (newB p sticky dir (BS.piston sticky (Dir.from3d (b1 &&& 7)) false) dir false true)) :=
    r2_spec n sticky dir p b1 t1 hgs1 hb
  rcases hr2 with h2 | ⟨hgs3, hw3, hwp3, hcr3, hbp3⟩
  · exact Or.inr (Or.inl h2)
  right; right
  have hq34 : X.Qx t3 t4 := by
    have := X.Sq0_bind (m := updateNeighborsAt n p .moving)
      (f := fun _ => updateNeighbourShapes n (BS.moving sticky dir) p 2 512)
      ((X.SQ.all n).updateNeighborsAt p .moving) (fun _ => (X.SQ.all n).updateNeighbourShapes _ _ _ _) t3 trivial
    exact this
  have hgs4 : GS t4 := (Qy.of_Qx (p.rel dir) hq34).gs hgs3
  refine ⟨hgs4, ?_, ?_, ?_, ?_⟩
  · refine Rl.trans hrl1 (Rl.trans (fun q hq => Or.inl ⟨(hcr3 q hq).1, (hcr3 q hq).2⟩) (Rl.of_qx p hq34))
  · intro q hq hqc
    obtain ⟨a1, a2⟩ := hk1 q hq hqc
    obtain ⟨b1', b2⟩ := hcr3 q hq
    exact ⟨CR_trans a1 (CR_trans b1' (hq34.1.2.2 q)), a2.trans (b2.trans (hq34.1.2.1 q).symm)⟩
  · have := hq34.1.2.2 p
    rw [hwp3] at this
    exact X.CR_from_moving this rfl
  · refine ⟨newB p sticky dir (BS.piston sticky (Dir.from3d (b1 &&& 7)) false) dir false true, ?_, rfl, rfl⟩
    rw [hq34.1.2.1 p]; exact hbp3


theorem prefix_spec' (n : Nat) (sticky : Bool) (dir : Dir) (e : Bool) (p : Pos) (b1 : Nat) (s : St)
    (hgs : GS s) (hst : s.world p = BS.piston sticky dir e) (t1 t2 t3 t4 : St)
    (h1 : t1 = ((retA n dir p).run s).2) (h2 : t2 = ((retP2a n sticky dir p).run t1).2)
    (h3 : t3 = ((retP2b sticky dir p b1).run t2).2) (h4 : t4 = ((retP3 n sticky dir p).run t3).2) :
    (t1.oos.isSome = true ∨ zeroTicks s < zeroTicks t1) ∨ t2.oos.isSome = true ∨ Pre sticky dir p s t4 := by
  subst h1 h2 h3 h4
  exact prefix_spec n sticky dir e p b1 s hgs hst

end UM.Speed.Ret

/-! ## (from P2RetFinal) -/
namespace UM.Speed.Ret
open UM UM.Speed

theorem beq_dir_iff (a b : Dir) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

theorem ite_le3 (c : Prop) [Decidable c] (n : Nat) : (if c then 3 - n else 0) ≤ 3 := by
  split <;> omega

theorem w_le3 (V : View) (p : Pos) : V.w p ≤ 3 := by
  unfold View.w
  cases V.world p with
  | moving s f =>
    simp only
    cases V.be p with
    | none => simp
    | some b => simp [rem]
  | piston s f e =>
    cases e
    · simp
    · simp only
      cases V.world (p.rel f 2) <;> cases V.be (p.rel f 2) <;> simp [ite_le3, rem]
  | _ => simp

theorem AV_of_Qs' {a b : St} (h : Qs a b) : AV 0 0 a.view b.view := by
  intro u L _ _ _ _
  have hw : ∀ p, CR (a.view.world p) (b.view.world p) := h.2.2
  have hb : ∀ p, a.view.be p = b.view.be p := fun p => by simp [St.view, h.2.1 p]
  obtain ⟨c1, c2⟩ := cnt_le_of_cr hw hb L
  refine ⟨c1, fun he => ?_⟩
  obtain ⟨hr, hp⟩ := c2 he
  refine ⟨?_, by omega⟩
  have : phi L u b.view = phi L u a.view := by
    rw [phi_eq, phi_eq]
    apply sumL_congr
    intro p hp; rw [hr p hp]
  omega

theorem w_ne_zero_two (V : View) (p : Pos) (sticky : Bool) (dir : Dir) (e : Bool)
    (h : V.world p = BS.piston sticky dir e) (hw : V.w p ≠ 0) :
    ∃ b, (V.world (p.rel dir 2)).isMoving = true ∧ V.be (p.rel dir 2) = some b ∧ b.extending = true ∧ b.dir = dir := by
  unfold View.w at hw
  rw [h] at hw
  cases e
  · simp at hw
  · simp only at hw
    cases hz : V.world (p.rel dir 2) with
    | moving a f =>
      rw [hz] at hw
      cases hb : V.be (p.rel dir 2) with
      | none => rw [hb] at hw; simp at hw
      | some b =>
        rw [hb] at hw
        simp only at hw
        by_cases hc : (b.extending && b.dir == dir && !b.source && realBS b.moved) = true
        · simp only [Bool.and_eq_true] at hc
          exact ⟨b, rfl, rfl, hc.1.1.1, (beq_dir_iff _ _).1 hc.1.1.2⟩
        · rw [if_neg hc] at hw; exact absurd rfl hw
    | _ => rw [hz] at hw; simp at hw


theorem hw_moving (E : St) (p : Pos) (sticky : Bool) (dir : Dir) (be : BE)
    (hw : E.world p = .moving sticky dir) (hb : E.beAt p = some be) :
    E.view.w p = 3 - be.progress ∧ E.view.real p = realBS be.moved := by
  constructor
  · unfold View.w; simp [St.view, hw, hb, BE.v, rem]
  · unfold View.real; simp [St.view, hw, hb, BE.v]

theorem av_of_rl {sticky : Bool} {dir : Dir} {e : Bool} {p : Pos} {s E : St}
    (hst : s.world p = BS.piston sticky dir e) (hrl : Rl p s E)
    (hwp : E.world p = .moving sticky dir)
    (hbp : ∃ be, E.beAt p = some be ∧ be.progress = 0 ∧ realBS be.moved = true) :
    AV 0 (3 - s.view.w p) s.view E.view := by
  obtain ⟨be, hbe, hprog, hreal⟩ := hbp
  have hh := hw_moving E p sticky dir be hwp hbe
  refine AV_rel s.view E.view p (3 - s.view.w p) ?_ ?_ ?_ ?_
  · intro q hq
    rcases hrl q hq with ⟨hc, hbq⟩ | ⟨hw, hn⟩
    · left; exact ⟨hc, by simp [St.view, hbq]⟩
    · right; exact ⟨hw, by simp [St.view, hn]⟩
  · intro s' f' h; simp [St.view, hst] at h
  · intro hr
    refine ⟨pw_real_piston sticky dir e s.view p (by simpa [St.view] using hst), ?_⟩
    rw [hh.1, hprog]
    have := w_le3 s.view p
    omega
  · intro _
    rw [hh.2]; exact hreal

theorem goal_of_rl {sticky : Bool} {dir : Dir} {e : Bool} {p : Pos} {s E : St}
    (hst : s.world p = BS.piston sticky dir e) (hF : Frame s E) (hrl : Rl p s E)
    (hwp : E.world p = .moving sticky dir)
    (hbp : ∃ be, E.beAt p = some be ∧ be.progress = 0 ∧ realBS be.moved = true) :
    Acq 0 (3 - s.view.w p) s E :=
  Acq_of_AV hF (av_of_rl hst hrl hwp hbp)

/-- what a step keeps of the piston cell. -/
def Keep (p : Pos) (a b : St) : Prop := Rl p a b ∧ b.world p = a.world p ∧ b.beAt p = a.beAt p

theorem Keep.refl (p : Pos) (a : St) : Keep p a a :=
  ⟨fun _ _ => Or.inl ⟨CR_refl _, rfl⟩, rfl, rfl⟩

theorem Keep.trans {p : Pos} {a b c : St} (h1 : Keep p a b) (h2 : Keep p b c) : Keep p a c :=
  ⟨Rl.trans h1.1 h2.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem Keep.of_qx {p : Pos} {a b : St} (h : X.Qx a b) (hm : (a.world p).isMoving = true) : Keep p a b :=
  ⟨Rl.of_qx p h, X.CR_from_moving (h.1.2.2 p) hm, h.1.2.1 p⟩

theorem Keep.of_qs {p : Pos} {a b : St} (h : Qs a b) (hm : (a.world p).isMoving = true) : Keep p a b :=
  ⟨fun q _ => Or.inl ⟨h.2.2 q, (h.2.1 q).symm⟩, X.CR_from_moving (h.2.2 p) hm, h.2.1 p⟩

theorem Keep.of_fin {p x : Pos} {a b : St} (hx : x ≠ p) (h : Fin x a b) (hm : (a.world p).isMoving = true) :
    Keep p a b :=
  ⟨Rl.of_fin hx h, X.CR_from_moving (h.1 p (Ne.symm hx)).1 hm, (h.1 p (Ne.symm hx)).2.symm⟩

theorem exit_ok {sticky : Bool} {dir : Dir} {e : Bool} {p : Pos} {s t E : St}
    (hst : s.world p = BS.piston sticky dir e) (hF : Frame s E) (hpre : Pre sticky dir p s t)
    (hk : Keep p t E) :
    ∃ S P, S ≤ 12 * P ∧ Acct S P 0 s E := by
  have hwp : E.world p = .moving sticky dir := by rw [hk.2.1]; exact hpre.wp
  have hbp : ∃ be, E.beAt p = some be ∧ be.progress = 0 ∧ realBS be.moved = true := by
    obtain ⟨be, h1, h2, h3⟩ := hpre.bp
    exact ⟨be, by rw [hk.2.2]; exact h1, h2, h3⟩
  refine ⟨0, 0, by omega, (Acq_iff 0 0 s E).2 ?_⟩
  exact (goal_of_rl hst hF (Rl.trans hpre.rl hk.1) hwp hbp).mono (by omega)


/-- [E2'] (same statement as `MbSplit'` of `P2Erase`): `MbSplit` with `BeOK` carried along. -/
def MbSplitB : Prop :=
  ∀ n p dir sticky ext (t : St), LiveMv t → BeOK t →
    ((moveBlocks (n+1) p dir sticky ext).run t).2.oos.isSome = true ∨
    (((moveBlocks (n+1) p dir sticky ext).run t).1 = false ∧ Qs t ((moveBlocks (n+1) p dir sticky ext).run t).2) ∨
    (((moveBlocks (n+1) p dir sticky ext).run t).1 = true ∧
      ∃ t1 r, Qs t t1 ∧ (ext = true → t1 = t) ∧ LiveMv t1 ∧ BeOK t1 ∧ resolve t1 p dir ext = some (true, r) ∧
        ((mbCore p dir sticky ext r).run t1).1 = true ∧
        Qs ((mbCore p dir sticky ext r).run t1).2 ((moveBlocks (n+1) p dir sticky ext).run t).2)

theorem moveBlocks_zero (p : Pos) (dir : Dir) (sticky ext : Bool) (s : St) :
    ((moveBlocks 0 p dir sticky ext).run s).2.oos.isSome = true := by
  rw [moveBlocks.eq_1]; exact outOfFuel_oos (α := Bool) s

theorem pull_goal (hS : MbSplitB) (hC : MbCoreAV') (hA : AVcomp) {n : Nat} {dir : Dir} {e : Bool} {p : Pos}
    {s t4 u tEnd : St} (hst : s.world p = BS.piston true dir e) (hpre : Pre true dir p s t4)
    (hq : X.Qx t4 u) (hw0 : s.view.w p = 0) (hFs : Frame s tEnd) (hoosE : tEnd.oos = none)
    (hE : tEnd = ((moveBlocks n p dir true false).run u).2) :
    ∃ S P, S ≤ 12 * P ∧ Acct S P 0 s tEnd := by
  have hgsu : GS u := (Qy.of_Qx (p.rel dir) hq).gs hpre.gs
  have hkeep : Keep p t4 u := Keep.of_qx hq (by rw [hpre.wp]; rfl)
  have hup : u.world p = .moving true dir := by rw [hkeep.2.1, hpre.wp]
  have hum : (u.world p).isMoving = true := by rw [hup]; rfl
  cases n with
  | zero =>
    exfalso
    have := moveBlocks_zero p dir true false u
    rw [← hE, hoosE] at this; simp at this
  | succ m =>
    have hLive : LiveMv u := fun q hq' => hgsu.gm q hq'
    have hBeOK : BeOK u := ⟨fun q id h => hgsu.sz q id h,
      fun q id h hr => hgsu.gp q _ (beAt_of_live u q id h hr)⟩
    rcases hS m p dir true false u hLive hBeOK with h | ⟨hfalse, hq2⟩ | ⟨htrue, t1', r, hqs1, -, hl1, hb1, hres, hmc, hq2⟩
    · exfalso; rw [← hE, hoosE] at h; simp at h
    · exact exit_ok hst hFs hpre (Keep.trans hkeep (by rw [hE]; exact Keep.of_qs hq2 hum))
    · have hrlu : Rl p s u := Rl.trans hpre.rl (Rl.of_qx p hq)
      have hnair_u : ∀ q, u.world q ≠ .air → s.world q ≠ .air := by
        intro q hqa
        by_cases hqp : q = p
        · subst hqp; rw [hst]; intro h; cases h
        · rcases hrlu q hqp with ⟨hc, _⟩ | ⟨hw, _⟩
          · intro h; rw [h] at hc; exact hqa (CR_air_l hc)
          · exact absurd hw hqa
      have hnair_t1 : ∀ q, t1'.world q ≠ .air → u.world q ≠ .air := by
        intro q h hu; apply h
        have := hqs1.2.2 q; rw [hu] at this; exact CR_air_l this
      have hp1 : t1'.world p = .moving true dir := by
        have := X.CR_from_moving (hqs1.2.2 p) hum; rw [this, hup]
      have hpne : t1'.world p ≠ .air := by rw [hp1]; intro h; cases h
      have hC' := hC p dir true false r t1' hl1 hb1 hpne hres hmc
      obtain ⟨hAV, -, -, -, -, hcov, -⟩ := hC'
      -- the pieces
      obtain ⟨be, hbe, hprog, hreal⟩ := hpre.bp
      have hbe_u : u.beAt p = some be := by rw [hkeep.2.2]; exact hbe
      have av1 : AV 0 (3 - s.view.w p) s.view u.view :=
        av_of_rl hst hrlu hup ⟨be, hbe_u, hprog, hreal⟩
      rw [hw0] at av1
      have av2 : AV 0 0 u.view t1'.view := AV_of_Qs' hqs1
      have av4 : AV 0 0 (((mbCore p dir true false r).run t1').2).view tEnd.view := by
        rw [hE]; exact AV_of_Qs' hq2
      have c1 := hA 0 (3 - 0) 0 0 s.view u.view t1'.view av1 av2 (fun q h => Or.inl (hnair_u q h))
      have c2 := hA (0+0) (3 - 0 + 0) _ _ s.view t1'.view _ c1 hAV
        (fun q h => Or.inl (hnair_u q (hnair_t1 q h)))
      have c3 := hA (0+0+r.toPush.length) (3 - 0 + 0 + _) 0 0 s.view _ tEnd.view c2 av4 (by
        intro q h
        rcases hcov q h with h' | h'
        · exact Or.inl (hnair_u q (hnair_t1 q h'))
        · right
          have := X.CR_from_moving (hq2.2.2 q) h'
          show tEnd.world q ≠ BS.air
          rw [hE, this]
          intro hh; rw [hh] at h'; cases h')
      have hacq := Acq_of_AV hFs c3
      obtain ⟨hd0, hnd, hlen, -⟩ := resolve_facts t1' p dir false r hres
      by_cases hS0 : r.toPush.length = 0
      · refine ⟨r.toPush.length, 0, by omega, (Acq_iff _ 0 s tEnd).2 ?_⟩
        refine (hacq.mono (by omega)).relaxS ?_
        omega
      · refine ⟨r.toPush.length, 1, by omega, (Acq_iff _ 1 s tEnd).2 ?_⟩
        have : 0 + 0 + r.toPush.length + 0 = r.toPush.length := by omega
        rw [this] at hacq
        exact hacq.mono (by omega)


theorem getBE_run_live (c : Pos) (t : St) (j : Nat) (hm : t.beMap c = some j) (hl : t.bes[j]!.removed = false) :
    (getBE c).run t = (some j, t) := by
  unfold getBE
  rw [X.getA']
  simp only [hm, hl, Bool.false_eq_true, if_false]
  rfl

theorem tailR_goal (hS : MbSplitB) (hC : MbCoreAV') (hA : AVcomp) {n : Nat} {dir : Dir} {e : Bool} {p : Pos}
    {b0 : Nat} {s t4 u tEnd : St} {ms : BS} (hst : s.world p = BS.piston true dir e) (hpre : Pre true dir p s t4)
    (hq : X.Qx t4 u) (hw0 : s.view.w p ≠ 0 → False) (hFs : Frame s tEnd) (hoosE : tEnd.oos = none)
    (hE : tEnd = ((tailR n dir p b0 true ms).run u).2) :
    ∃ S P, S ≤ 12 * P ∧ Acct S P 0 s tEnd := by
  have hcp : p.rel dir ≠ p := rel_ne_self' p dir
  have hgsu : GS u := (Qy.of_Qx (p.rel dir) hq).gs hpre.gs
  have hkeep : Keep p t4 u := Keep.of_qx hq (by rw [hpre.wp]; rfl)
  have hup : u.world p = .moving true dir := by rw [hkeep.2.1, hpre.wp]
  have hum : (u.world p).isMoving = true := by rw [hup]; rfl
  by_cases hcnd : (b0 != 1 || ms.isAir || !u.isPushable ms (p.rel dir 2) dir.opp false dir
     || (ms.pushReaction != .pushPull && ms.btype != .piston && ms.btype != .stickyPiston)) = true
  · rw [tailR_run_set n dir p b0 true ms u hcnd] at hE
    rcases sb_air n .removeBlock (p.rel dir) u hgsu with h | h
    · exfalso; rw [← hE, hoosE] at h; simp at h
    · rw [← hE] at h
      exact exit_ok hst hFs hpre (Keep.trans hkeep (Keep.of_fin hcp h hum))
  · rw [tailR_run_move n dir p b0 true ms u hcnd] at hE
    have hw : s.view.w p = 0 := by
      by_cases h : s.view.w p = 0
      · exact h
      · exact (hw0 h).elim
    exact pull_goal hS hC hA hst hpre hq hw hFs hoosE hE


theorem beAt_some_live (t : St) (c : Pos) (b : BE) (h : t.beAt c = some b) :
    ∃ j, t.beMap c = some j ∧ t.bes[j]!.removed = false ∧ t.bes[j]! = b := by
  unfold St.beAt at h
  cases hm : t.beMap c with
  | none => simp [hm] at h
  | some j =>
    simp only [hm] at h
    by_cases hr : t.bes[j]!.removed = true
    · simp [hr] at h
    · have hr' : t.bes[j]!.removed = false := by simpa using hr
      simp [hr'] at h
      exact ⟨j, rfl, hr', h⟩

theorem tail_sticky (hS : MbSplitB) (hC : MbCoreAV') (hA : AVcomp) {n : Nat} {dir : Dir} {e : Bool} {p : Pos}
    {b0 : Nat} {s t4 tEnd : St} (hst : s.world p = BS.piston true dir e) (hpre : Pre true dir p s t4)
    (r46 : s.view.w p ≠ 0 → ∃ b, t4.beAt (p.rel dir 2) = some b ∧ b.dir = dir ∧ b.extending = true ∧
      (t4.world (p.rel dir 2)).isMoving = true)
    (hFs : Frame s tEnd) (hFs4 : Frame s t4) (hoosE : tEnd.oos = none) (hzE : zeroTicks tEnd = zeroTicks s)
    (hE : tEnd = ((tailS n dir p b0).run t4).2) :
    ∃ S P, S ≤ 12 * P ∧ Acct S P 0 s tEnd := by
  have htwo : p.rel dir 2 ≠ p := rel_ne_self p dir 2 (by decide)
  rw [tailS_eq] at hE
  by_cases hmv : (t4.world (p.rel dir 2)).isMoving = true
  · obtain ⟨a, f, hms⟩ : ∃ a f, t4.world (p.rel dir 2) = .moving a f := by
      cases h : t4.world (p.rel dir 2) <;> simp_all [BS.isMoving]
    rw [hms] at hE
    obtain ⟨o, t', hg⟩ : ∃ o t', (getBE (p.rel dir 2)).run t4 = (o, t') := ⟨_, _, rfl⟩
    cases o with
    | none =>
      have h1 : ((getBE (p.rel dir 2)).run t4).1 = none := by rw [hg]
      rw [tailM_none n dir p b0 a f t4 h1, hg] at hE
      have hq : X.Qx t4 t' := by
        have := X.Sq_getBE (p.rel dir 2) t4 trivial; rw [hg] at this; exact this
      refine tailR_goal hS hC hA hst hpre hq (fun hw => ?_) hFs hoosE hE
      obtain ⟨b, hb, -, -, -⟩ := r46 hw
      obtain ⟨j, hm, hl, -⟩ := beAt_some_live t4 _ b hb
      have := getBE_run_live (p.rel dir 2) t4 j hm hl
      rw [hg] at this
      cases this
    | some j =>
      have h1 : ((getBE (p.rel dir 2)).run t4).1 = some j := by rw [hg]
      obtain ⟨hm, hl, ht'⟩ := getBE_run_some (p.rel dir 2) t4 j h1
      rw [tailM_some n dir p b0 a f t4 j h1 t4 ht'] at hE
      by_cases hce : (t4.bes[j]!.dir == dir && t4.bes[j]!.extending) = true
      · rw [if_pos hce] at hE
        cases n with
        | zero =>
          exfalso
          have : ((beFinalTick 0 j).run t4).2.oos.isSome = true := by
            rw [beFinalTick.eq_1]; exact outOfFuel_oos (α := Unit) t4
          rw [← hE, hoosE] at this; simp at this
        | succ k =>
          rcases ft_spec k t4 j (p.rel dir 2) hpre.gs hm hl with h | h | h | h
          · exfalso; rw [← hE, hoosE] at h; simp at h
          · exfalso
            have := zeroTicks_mono hFs4.1
            rw [← hE] at h; omega
          · refine exit_ok hst hFs hpre ?_
            rw [hE, h]; exact Keep.refl p t4
          · refine exit_ok hst hFs hpre ?_
            rw [hE]; exact Keep.of_fin htwo h (by rw [hpre.wp]; rfl)
      · rw [if_neg hce] at hE
        refine tailR_goal hS hC hA hst hpre (X.Qx.refl t4) (fun hw => ?_) hFs hoosE hE
        obtain ⟨b, hb, hdir, hext, -⟩ := r46 hw
        have h2 := beAt_of_live t4 _ j hm hl
        rw [hb] at h2
        have h3 : b = t4.bes[j]! := Option.some.inj h2
        apply hce
        rw [← h3, hdir, hext]
        simp [(beq_dir_iff dir dir).2 rfl]
  · have hnm : (t4.world (p.rel dir 2)).isMoving = false := by simpa using hmv
    rw [tailM_nm n dir p b0 _ hnm] at hE
    exact tailR_goal hS hC hA hst hpre (X.Qx.refl t4) (fun hw => by obtain ⟨b, -, -, -, hm⟩ := r46 hw; exact hmv hm) hFs hoosE hE

theorem tail_nonsticky {n : Nat} {dir : Dir} {e : Bool} {p : Pos} {b0 : Nat} {s t4 tEnd : St}
    (hst : s.world p = BS.piston false dir e) (hpre : Pre false dir p s t4)
    (hFs : Frame s tEnd) (hoosE : tEnd.oos = none)
    (hE : tEnd = ((retTail n false dir p b0).run t4).2) :
    ∃ S P, S ≤ 12 * P ∧ Acct S P 0 s tEnd := by
  have hcp : p.rel dir ≠ p := rel_ne_self' p dir
  rw [retTail_false] at hE
  have hE' : tEnd = ((setBlock n .removeBlock (p.rel dir) .air 3 512).run t4).2 := hE
  rcases sb_air n .removeBlock (p.rel dir) t4 hpre.gs with h | h
  · exfalso; rw [← hE', hoosE] at h; simp at h
  · rw [← hE'] at h
    exact exit_ok hst hFs hpre (Keep.of_fin hcp h (by rw [hpre.wp]; rfl))

end UM.Speed.Ret

/-! ## (from P2Ret) -/
/-
  UM.Speed.P2Ret : the retraction branch `RetFact` (piston event b0 ∈ {1,2}, signal off).
  Pieces: P2RetDec (decomposition of `pistonEv`), P2RetBE/P2RetFT/P2RetSB/P2RetR2 (block-entity bookkeeping,
  finalTick, setBlock-to-air, piston-to-moving), P2RetAV/P2RetPre/P2RetFinal (accounting and assembly).
  Result: `retFrom' : MbSplitB → MbCoreAV' → AVcomp → RetFact`  (`MbSplitB` = `MbSplit'` of P2Erase).
-/

namespace UM.Speed.Ret
open UM UM.Speed

theorem retFrom' : MbSplitB → MbCoreAV' → AVcomp → RetFact := by
  intro hS hC hA n sticky dir e p b0 b1 s hst hinv hh hoos hsig hb hres hz
  have hgs : GS s := GS_of_inv hinv
  have hF0 : Frame s ((pistonEv n sticky dir p b0 b1).run s).2 := by
    have := frame_ev (n+1) (BS.piston sticky dir e) p b0 b1 s
    rw [triggerEvent_piston] at this
    exact this
  obtain ⟨t1, h1⟩ : ∃ t1, t1 = ((retA n dir p).run s).2 := ⟨_, rfl⟩
  obtain ⟨t2, h2⟩ : ∃ t2, t2 = ((retP2a n sticky dir p).run t1).2 := ⟨_, rfl⟩
  obtain ⟨t3, h3⟩ : ∃ t3, t3 = ((retP2b sticky dir p b1).run t2).2 := ⟨_, rfl⟩
  obtain ⟨t4, h4⟩ : ∃ t4, t4 = ((retP3 n sticky dir p).run t3).2 := ⟨_, rfl⟩
  obtain ⟨tEnd, hT⟩ : ∃ tEnd, tEnd = ((retTail n sticky dir p b0).run t4).2 := ⟨_, rfl⟩
  have hEnd : ((pistonEv n sticky dir p b0 b1).run s).2 = tEnd := by
    rw [run_pistonEv_ret n sticky dir p b0 b1 s hsig hb, retBody_run, retRest_eq, hT, h4, h3, h2, h1]
    rfl
  rw [hEnd] at hres hz hF0 ⊢
  have F1 : Frame s t1 := by rw [h1]; exact frame_retA n dir p s
  have F2 : Frame t1 t2 := by rw [h2]; exact frame_retP2a n sticky dir p t1
  have F3 : Frame t2 t3 := by rw [h3]; exact frame_retP2b sticky dir p b1 t2
  have F4 : Frame t3 t4 := by rw [h4]; exact frame_retP3 n sticky dir p t3
  have F5 : Frame t4 tEnd := by rw [hT]; exact frame_retTail n sticky dir p b0 t4
  have noBad : ∀ t', Frame t' tEnd → (t'.oos.isSome = true ∨ zeroTicks s < zeroTicks t') → False := by
    intro t' hF hbad
    rcases hbad with hbad | hbad
    · have := hF.2.2 hbad; rw [hres] at this; simp at this
    · have := zeroTicks_mono hF.1; omega
  rcases prefix_spec' n sticky dir e p b1 s hgs hst t1 t2 t3 t4 h1 h2 h3 h4 with hb1 | hb2 | hpre
  · exact (noBad t1 (frame_trans F2 (frame_trans F3 (frame_trans F4 F5))) hb1).elim
  · exact (noBad t2 (frame_trans F3 (frame_trans F4 F5)) (Or.inl hb2)).elim
  · cases sticky
    · exact tail_nonsticky hst hpre hF0 hres hT
    · have hFs4 : Frame s t4 := frame_trans F1 (frame_trans F2 (frame_trans F3 F4))
      have hE : tEnd = ((tailS n dir p b0).run t4).2 := by rw [hT, retTail_true]
      refine tail_sticky hS hC hA hst hpre ?_ hF0 hFs4 hres hz hE
      intro hw
      obtain ⟨b, hmov, hbv, hext, hdir⟩ := w_ne_zero_two s.view p true dir e (by simpa [St.view] using hst) hw
      have hbv' : (s.beAt (p.rel dir 2)).map BE.v = some b := hbv
      obtain ⟨be, hbe, hbeq⟩ : ∃ be, s.beAt (p.rel dir 2) = some be ∧ be.v = b := by
        cases h : s.beAt (p.rel dir 2) with
        | none => rw [h] at hbv'; cases hbv'
        | some be => rw [h] at hbv'; exact ⟨be, rfl, Option.some.inj hbv'⟩
      have hne1 : p.rel dir 2 ≠ p := rel_ne_self p dir 2 (by decide)
      have hne2 : p.rel dir 2 ≠ p.rel dir := pos_ne_of_ne p dir 2 1 (by decide)
      obtain ⟨hcr, hba⟩ := hpre.kp (p.rel dir 2) hne1 hne2
      refine ⟨be, by rw [← hba]; exact hbe, ?_, ?_, ?_⟩
      · rw [← hbeq] at hdir; exact hdir
      · rw [← hbeq] at hext; exact hext
      · rw [← CR_isMoving hcr]; exact hmov

end UM.Speed.Ret
