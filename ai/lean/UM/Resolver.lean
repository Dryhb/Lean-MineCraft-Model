/-
  UM.Resolver : PistonStructureResolver [PistonStructureResolver:12-204], a pure function of the world.
  Every function takes a fuel argument that decreases on each call/iteration; `none` = fuel exhausted
  (cannot happen with `resolverFuel`, the real recursion is bounded by the 12-block limit; ASSUMPTIONS D4).
  `some (b, r)` = Java return value b with resolver lists r.
-/
import UM.State

namespace UM

/-- [PistonStructureResolver:64-66] -/
def BS.isSticky : BS → Bool
  | .slime | .honey => true
  | _ => false

/-- [PistonStructureResolver:68-74] -/
def canStick (a b : BS) : Bool :=
  if a == .honey && b == .slime then false
  else if a == .slime && b == .honey then false
  else a.isSticky || b.isSticky

structure RCtx where
  pistonPos : Pos
  pistonDir : Dir
  pushDir : Dir
  extending : Bool

structure RSt where
  toPush : List Pos := []
  toDestroy : List Pos := []
  deriving Repr

/-- reorderListAtCollision [PistonStructureResolver:164-175] -/
def reorder (l : List Pos) (blocksAdded collisionPos : Nat) : List Pos :=
  let n := l.length
  (l.take collisionPos) ++ (l.drop (n - blocksAdded)) ++ ((l.drop collisionPos).take (n - blocksAdded - collisionPos))

/-- List.indexOf (-1 = none). -/
def idxOf (l : List Pos) (p : Pos) : Option Nat := l.findIdx? (· == p)

def resolverFuel : Nat := 4096

section
variable (s : St) (c : RCtx)

/-- Backward sticky-chain loop of addBlockLine [PistonStructureResolver:99-113].
    none = fuel out; some none = "return false" (line 111); some (some blockCount) = loop exit. -/
def stickyChain (size : Nat) (start : Pos) : Nat → BS → Nat → Option (Option Nat)
  | 0, _, _ => none
  | k+1, ns, blockCount =>
    if !ns.isSticky then some (some blockCount)
    else
      let pos := start.rel c.pushDir.opp (blockCount : Int)
      let ns' := s.get pos
      if ns'.isAir || !canStick ns ns' || !s.isPushable ns' pos c.pushDir false c.pushDir.opp
          || pos == c.pistonPos then
        some (some blockCount)
      else if blockCount + 1 + size > 12 then some none
      else stickyChain size start k ns' (blockCount + 1)

mutual
/-- addBlockLine [PistonStructureResolver:76-162] -/
def addBlockLine : Nat → RSt → Pos → Dir → Option (Bool × RSt)
  | 0, _, _, _ => none
  | n+1, r, start, dir =>
    let ns := s.get start
    if ns.isAir then some (true, r)                                          -- [78-80]
    else if !s.isPushable ns start c.pushDir false dir then some (true, r)  -- [82-84]
    else if start == c.pistonPos then some (true, r)                         -- [86-88]
    else if r.toPush.contains start then some (true, r)                      -- [90-92]
    else if 1 + r.toPush.length > 12 then some (false, r)                    -- [94-97]
    else match stickyChain s c r.toPush.length start 16 ns 1 with           -- [99-113]
      | none => none
      | some none => some (false, r)
      | some (some blockCount) =>
        -- [115-120]: add start - (blockCount-1)*pushDir ... start (farthest back first)
        let added := (List.range blockCount).reverse.map (fun (i : Nat) => start.rel c.pushDir.opp (i : Int))
        forward n { r with toPush := r.toPush ++ added } start blockCount 1

/-- `while (true)` loop of addBlockLine [PistonStructureResolver:122-161] -/
def forward : Nat → RSt → Pos → Nat → Nat → Option (Bool × RSt)
  | 0, _, _, _, _ => none
  | n+1, r, start, blocksAdded, i =>
    let pos := start.rel c.pushDir (i : Int)
    match idxOf r.toPush pos with
    | some cp =>                                                             -- [126-138]
      branchLoop n { r with toPush := reorder r.toPush blocksAdded cp } 0 (cp + blocksAdded)
    | none =>
      let ns := s.get pos
      if ns.isAir then some (true, r)                                        -- [141-143]
      else if !s.isPushable ns pos c.pushDir true c.pushDir || pos == c.pistonPos then
        some (false, r)                                                      -- [145-147]
      else if ns.pushReaction == .popped then
        some (true, { r with toDestroy := r.toDestroy ++ [pos] })            -- [149-152]
      else if r.toPush.length ≥ 12 then some (false, r)                      -- [154-156]
      else forward n { r with toPush := r.toPush ++ [pos] } start (blocksAdded + 1) (i + 1)

/-- for (j = 0; j <= last; j++) { if sticky(toPush[j]) && !addBranchingBlocks ... } [130-135] -/
def branchLoop : Nat → RSt → Nat → Nat → Option (Bool × RSt)
  | 0, _, _, _ => none
  | n+1, r, j, last =>
    if j > last then some (true, r)
    else match r.toPush[j]? with
      | none => none
      | some bp =>
        if (s.get bp).isSticky then
          match addBranching n r bp with
          | none => none
          | some (false, r') => some (false, r')
          | some (true, r') => branchLoop n r' (j + 1) last
        else branchLoop n r (j + 1) last

/-- addBranchingBlocks [PistonStructureResolver:177-191] -/
def addBranching : Nat → RSt → Pos → Option (Bool × RSt)
  | 0, _, _ => none
  | n+1, r, fromPos => dirLoop n r fromPos (s.get fromPos) Dir.values

def dirLoop : Nat → RSt → Pos → BS → List Dir → Option (Bool × RSt)
  | 0, _, _, _, _ => none
  | _+1, r, _, _, [] => some (true, r)
  | n+1, r, fromPos, fs, d :: ds =>
    if d.axis != c.pushDir.axis then
      let np := fromPos.rel d
      if canStick (s.get np) fs then
        match addBlockLine n r np d with
        | none => none
        | some (false, r') => some (false, r')
        | some (true, r') => dirLoop n r' fromPos fs ds
      else dirLoop n r fromPos fs ds
    else dirLoop n r fromPos fs ds
end

/-- for (i = 0; i < toPush.size(); i++) in resolve [PistonStructureResolver:53-58] -/
def resolveLoop : Nat → RSt → Nat → Option (Bool × RSt)
  | 0, _, _ => none
  | k+1, r, i =>
    match r.toPush[i]? with
    | none => some (true, r)
    | some pos =>
      if (s.get pos).isSticky then
        match addBranching s c resolverFuel r pos with
        | none => none
        | some (false, r') => some (false, r')
        | some (true, r') => resolveLoop k r' (i + 1)
      else resolveLoop k r (i + 1)

end

/-- Constructor [PistonStructureResolver:23-35]. -/
def RCtx.mk' (pistonPos : Pos) (dir : Dir) (extending : Bool) : RCtx :=
  { pistonPos, pistonDir := dir, extending, pushDir := if extending then dir else dir.opp }

/-- resolve() [PistonStructureResolver:37-62]. -/
def resolve (s : St) (pistonPos : Pos) (dir : Dir) (extending : Bool) : Option (Bool × RSt) :=
  let c := RCtx.mk' pistonPos dir extending
  let start := if extending then pistonPos.rel dir else pistonPos.rel dir 2
  let ns := s.get start
  if !s.isPushable ns start c.pushDir false c.pistonDir then
    if extending && ns.pushReaction == .popped then some (true, { toDestroy := [start] })
    else some (false, {})
  else
    match addBlockLine s c resolverFuel {} start c.pushDir with
    | none => none
    | some (false, r) => some (false, r)
    | some (true, r) => resolveLoop s c 64 r 0

end UM
