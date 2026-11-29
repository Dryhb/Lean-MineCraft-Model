import UM.Speed.P2Split
import UM.Speed.P2EraseA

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
