/-
UM.Flat.Engine: flat (array-based) Lean engine for the pin-hole brute force.
Function-by-function transcription of the LOCKED C engine ai/flat/c/umflat.c, itself a transcription of the Lean model
(UM/{Basic,Block,State,Resolver,HashOrder,Engine,Tick}.lean) and of the pin-hole driver of UM/BruteMain.lean.
Imports nothing from the model on purpose (speed experiment, 2026-12-05).
STATUS: UNTRUSTED like umflat.c: NOT yet proved equal to `UM.serverTick`; checked by outcome bytes against `umbrute`.

Layout = umflat.c: positions are indices in a 16x256x16 box (x fastest, then z, then y); relative = add an offset;
every written cell keeps MG = 6 cells from the box faces (else code 254). The world is three arrays (block, BE id,
ticker id); written cells are listed in `tlist` (reset + snapshots). Fuel as in the model (0 = setOos). An abort
(253 = setOos, 254 = box overflow; first one wins) sets `ab` and the engine keeps running on defaults like the Lean
model does after setOos; the driver checks `ab` after every step (C: longjmp).
-/
namespace UM.Flat

abbrev Pos := UInt32
abbrev BS := UInt32

/-! ## Basic -/
def BX : Nat := 16
def BY : Nat := 256
def BZ : Nat := 16
def MG : Nat := 6
def NCELL : Nat := BX * BY * BZ
def NONE : UInt32 := 0xFFFFFFFF

/-- Directions: 0 down, 1 up, 2 north, 3 south, 4 west, 5 east. -/
@[inline] def OFF : Nat → UInt32
  | 0 => (0 : UInt32) - 256 | 1 => 256 | 2 => (0 : UInt32) - 16 | 3 => 16 | 4 => (0 : UInt32) - 1 | _ => 1
@[inline] def rel (p : Pos) (d k : Nat) : Pos := p + UInt32.ofNat k * OFF d
@[inline] def opp (d : Nat) : Nat := d ^^^ 1
/-- UPDATE_ORDER = W E D U N S -/
@[inline] def UO : Nat → Nat | 0 => 4 | 1 => 5 | 2 => 0 | 3 => 1 | 4 => 2 | _ => 3
/-- SHAPE_ORDER = W E N S D U -/
@[inline] def SO : Nat → Nat | 0 => 4 | 1 => 5 | 2 => 2 | 3 => 3 | 4 => 0 | _ => 1
@[inline] def any6 (f : Nat → Bool) : Bool := f 0 || f 1 || f 2 || f 3 || f 4 || f 5

/-! ## Block: packed like umflat.c (type:4 | facing:3 | b1 | b2 | b3 | instrument:2 | note:5) -/
@[inline] def TY (b : BS) : Nat := (b &&& 15).toNat
@[inline] def FA (b : BS) : Nat := ((b >>> 4) &&& 7).toNat
@[inline] def B1 (b : BS) : Bool := (b >>> 7) &&& 1 != 0
@[inline] def B2 (b : BS) : Bool := (b >>> 8) &&& 1 != 0
@[inline] def B3 (b : BS) : Bool := (b >>> 9) &&& 1 != 0
@[inline] def INS (b : BS) : Nat := ((b >>> 10) &&& 3).toNat
@[inline] def NOTEV (b : BS) : Nat := ((b >>> 12) &&& 31).toNat
@[inline] def bit (c : Bool) (k : UInt32) : UInt32 := if c then k else 0
@[inline] def mk (t f : Nat) (b1 b2 b3 : Bool) : BS :=
  UInt32.ofNat t ||| UInt32.ofNat f <<< 4 ||| bit b1 128 ||| bit b2 256 ||| bit b3 512
-- types: 0 air 1 sandstone 2 glass 3 terracotta 4 redstone block 5 slime 6 honey 7 observer 8 note 9 lamp
--        10 piston 11 head 12 moving 13 trapdoor, BType only: 14 sticky piston
def AIR : BS := 0
def RSB : BS := 4
@[inline] def OBS (f : Nat) (pw : Bool) : BS := mk 7 f pw false false
@[inline] def NOTE (i k : Nat) (pw : Bool) : BS := mk 8 0 pw false false ||| UInt32.ofNat i <<< 10 ||| UInt32.ofNat k <<< 12
@[inline] def LAMP (lit : Bool) : BS := mk 9 0 lit false false
@[inline] def PISTON (sticky : Bool) (f : Nat) (ext : Bool) : BS := mk 10 f ext sticky false
@[inline] def HEAD (sticky : Bool) (f : Nat) (sh : Bool) : BS := mk 11 f sh sticky false
@[inline] def MOVING (sticky : Bool) (f : Nat) : BS := mk 12 f false sticky false
@[inline] def TRAP (f : Nat) (top opn pw : Bool) : BS := mk 13 f pw top opn

@[inline] def btype (b : BS) : Nat := if TY b == 10 && B2 b then 14 else TY b
@[inline] def hasBE (b : BS) : Bool := TY b == 12
@[inline] def conductor (b : BS) : Bool := let t := TY b; t == 1 || t == 3 || t == 5 || t == 8 || t == 9
@[inline] def signalB (b : BS) (d : Nat) : Bool := if TY b == 7 then B1 b && FA b == d else TY b == 4
@[inline] def directSignalB (b : BS) (d : Nat) : Bool := TY b == 7 && B1 b && FA b == d
/-- 0 harp 1 basedrum 2 hat 3 bass -/
@[inline] def instrument (b : BS) : Nat :=
  let t := TY b; if t == 2 then 2 else if t == 1 || t == 7 || t == 3 then 1 else if t == 8 then 3 else 0
@[inline] def facing (b : BS) : Nat :=
  let t := TY b; if t == 10 || t == 11 || t == 12 || t == 7 || t == 3 then FA b else 2
/-- 0 push_pull 1 push 2 immovable -/
@[inline] def pushReaction (b : BS) : Nat := let t := TY b; if t == 10 || t == 11 then 2 else if t == 3 then 1 else 0
@[inline] def isStickyB (b : BS) : Bool := TY b == 5 || TY b == 6
@[inline] def canStick (a b : BS) : Bool :=
  if (TY a == 6 && TY b == 5) || (TY a == 5 && TY b == 6) then false else isStickyB a || isStickyB b

/-! ## State -/
structure BE where
  pos : Pos
  cached : BS
  moved : BS
  dir : Nat
  extending : Bool
  source : Bool
  progress : Nat := 0
  progressO : Nat := 0
  removed : Bool := false
  hasLevel : Bool := false
  lastTicked : Nat := 0
deriving Inhabited

structure STick where
  pos : Pos
  type : Nat
  trigger : Nat
  sub : Nat
deriving Inhabited

structure BEv where
  pos : Pos
  type : Nat
  b0 : Nat
  b1 : Nat
deriving Inhabited, BEq

structure St where
  bs : Array BS              -- world
  beAt : Array UInt32        -- beMap (NONE = none)
  tkAt : Array UInt32        -- tickerAt
  touched : ByteArray
  tlist : Array Pos          -- cells ever written, in first-write order
  ox : UInt32
  oy : UInt32
  oz : UInt32
  gameTime : Nat
  subTick : Nat
  ticks : Array STick
  ev : Array BEv
  handling : Bool
  bes : Array BE             -- BE heap, slots never freed (= Lean)
  wr : Array UInt32          -- ticker wrappers -> BE id (NONE = removed)
  tickers : Array UInt32
  pendingT : Array UInt32
  tickingBE : Bool
  stP : Array Pos            -- neighbour-update stack (top = last), 8-byte entries split in two arrays
  stW : Array UInt32
  adP : Array Pos            -- `added`
  adW : Array UInt32
  upCount : Nat
  ab : Nat                   -- 0, 253 (setOos), 254 (box overflow)

abbrev M := StateM St

@[inline] def rd {α : Type} (f : St → α) : M α := fun s => (f s, s)
@[inline] def bsAt (s : St) (p : Pos) : BS := s.bs.getD p.toNat 0
@[inline] def getB (p : Pos) : M BS := rd (bsAt · p)
@[inline] def abort (c : Nat) : M Unit := modify fun s => if s.ab == 0 then { s with ab := c } else s
def oos {α : Type} [Inhabited α] : M α := do abort 253; pure default
@[inline] def beOf (s : St) (id : UInt32) : BE := s.bes.getD id.toNat default
@[inline] def modBE (id : UInt32) (f : BE → BE) : M Unit := modify fun s => { s with bes := s.bes.modify id.toNat f }

@[inline] def inner (i : Nat) : Bool :=
  let x := i % BX; let z := (i / BX) % BZ; let y := i / (BX * BZ)
  x ≥ MG && x < BX - MG && z ≥ MG && z < BZ - MG && y ≥ MG && y < BY - MG

/-- cmut: make p a written cell (false = outside the inner box: code 254, the write is dropped) -/
def touch (p : Pos) : M Bool := modifyGet fun s =>
  let i := p.toNat
  if i < NCELL && s.touched.get! i != 0 then (true, s)
  else if i < NCELL && inner i then (true, { s with touched := s.touched.set! i 1, tlist := s.tlist.push p })
  else (false, if s.ab == 0 then { s with ab := 254 } else s)

def writeCell (p : Pos) (v : BS) : M Unit := do
  if ← touch p then modify fun s => { s with bs := s.bs.set! p.toNat v }
def setBeAt (p : Pos) (v : UInt32) : M Unit := do
  if ← touch p then modify fun s => { s with beAt := s.beAt.set! p.toNat v }
def setTkAt (p : Pos) (v : UInt32) : M Unit := do
  if ← touch p then modify fun s => { s with tkAt := s.tkAt.set! p.toNat v }

def hasTick (s : St) (p : Pos) (t : Nat) : Bool := s.ticks.any fun k => k.type == t && k.pos == p
def directSignalTo (s : St) (p : Pos) : Bool := any6 fun d => directSignalB (bsAt s (rel p d 1)) d
def hasSignal (s : St) (p : Pos) (d : Nat) : Bool :=
  let st := bsAt s p; signalB st d || (conductor st && directSignalTo s p)
def hasNeighborSignal (s : St) (p : Pos) : Bool := any6 fun d => hasSignal s (rel p d 1) d
def pistonSignal (s : St) (p : Pos) (f : Nat) : Bool :=
  any6 (fun d => d != f && hasSignal s (rel p d 1) d) || hasSignal s p 0 ||
  (let u := rel p 1 1; any6 fun d => d != 0 && hasSignal s (rel u d 1) d)
/-- isPushable st dir _ conn (`popped` never arises) -/
def isPushable (st : BS) (dir conn : Nat) : Bool :=
  if st == AIR then true
  else if TY st == 10 then !B1 st
  else if TY st == 12 then false
  else match pushReaction st with | 2 => false | 1 => dir == conn | _ => true
def fittingBase (head base : BS) : Bool :=
  TY head == 11 && TY base == 10 && B1 base && B2 head == B2 base && FA head == FA base
def headSurvives (s : St) (head : BS) (p : Pos) : Bool :=
  let base := bsAt s (rel p (opp (facing head)) 1)
  fittingBase head base || (TY base == 12 && FA base == facing head)
def noteInstrument (s : St) (p : Pos) : Nat := instrument (bsAt s (rel p 0 1))

/-! ## Resolver (pure; result 0 = some false, 1 = some true, 2 = none) -/
def RFALSE : Nat := 0
def RTRUE : Nat := 1
def RNONE : Nat := 2

/-- 0 = none, 1 = some none, k + 2 = some (some k) -/
def stickyChain (s : St) (pp : Pos) (pd size : Nat) (start : Pos) : Nat → BS → Nat → Nat
  | 0, _, _ => 0
  | k + 1, ns, bc =>
    if !isStickyB ns then bc + 2 else
    let pos := rel start (opp pd) bc
    let ns2 := bsAt s pos
    if ns2 == AIR || !canStick ns ns2 || !isPushable ns2 pd (opp pd) || pos == pp then bc + 2
    else if bc + 1 + size > 12 then 1
    else stickyChain s pp pd size start k ns2 (bc + 1)

def reorder (r : Array Pos) (blocksAdded cp : Nat) : Array Pos := Id.run do
  let n := r.size
  let a := n - blocksAdded
  let c := n - blocksAdded - cp
  let mut o : Array Pos := #[]
  for i in [0:min cp n] do o := o.push r[i]!
  for i in [a:n] do o := o.push r[i]!
  for i in [cp:min n (cp + c)] do o := o.push r[i]!
  return o

mutual
def addBlockLine (s : St) (pp : Pos) (pd : Nat) : Nat → Array Pos → Pos → Nat → Nat × Array Pos
  | 0, r, _, _ => (RNONE, r)
  | n + 1, r, start, dir =>
    let ns := bsAt s start
    if ns == AIR || !isPushable ns pd dir || start == pp || r.contains start then (RTRUE, r)
    else if 1 + r.size > 12 then (RFALSE, r)
    else
      let code := stickyChain s pp pd r.size start 16 ns 1
      if code == 0 then (RNONE, r)
      else if code == 1 then (RFALSE, r)
      else
        let bc := code - 2
        let r := (List.range bc).foldr (fun i r => r.push (rel start (opp pd) i)) r
        forward s pp pd n r start bc 1
def forward (s : St) (pp : Pos) (pd : Nat) : Nat → Array Pos → Pos → Nat → Nat → Nat × Array Pos
  | 0, r, _, _, _ => (RNONE, r)
  | n + 1, r, start, blocksAdded, i =>
    let pos := rel start pd i
    match r.idxOf? pos with
    | some cp => branchLoop s pp pd n (reorder r blocksAdded cp) 0 (cp + blocksAdded)
    | none =>
      let ns := bsAt s pos
      if ns == AIR then (RTRUE, r)
      else if !isPushable ns pd pd || pos == pp then (RFALSE, r)
      else if r.size ≥ 12 then (RFALSE, r)
      else forward s pp pd n (r.push pos) start (blocksAdded + 1) (i + 1)
def branchLoop (s : St) (pp : Pos) (pd : Nat) : Nat → Array Pos → Nat → Nat → Nat × Array Pos
  | 0, r, _, _ => (RNONE, r)
  | n + 1, r, j, last =>
    if j > last then (RTRUE, r)
    else if j ≥ r.size then (RNONE, r)
    else
      let bp := r[j]!
      if isStickyB (bsAt s bp) then
        let (v, r) := addBranching s pp pd n r bp
        if v != RTRUE then (v, r) else branchLoop s pp pd n r (j + 1) last
      else branchLoop s pp pd n r (j + 1) last
def addBranching (s : St) (pp : Pos) (pd : Nat) : Nat → Array Pos → Pos → Nat × Array Pos
  | 0, r, _ => (RNONE, r)
  | n + 1, r, frm => dirLoop s pp pd n r frm (bsAt s frm) 0
def dirLoop (s : St) (pp : Pos) (pd : Nat) : Nat → Array Pos → Pos → BS → Nat → Nat × Array Pos
  | 0, r, _, _, _ => (RNONE, r)
  | n + 1, r, frm, fs, di =>
    if di ≥ 6 then (RTRUE, r)
    else if di / 2 != pd / 2 && canStick (bsAt s (rel frm di 1)) fs then
      let (v, r) := addBlockLine s pp pd n r (rel frm di 1) di
      if v != RTRUE then (v, r) else dirLoop s pp pd n r frm fs (di + 1)
    else dirLoop s pp pd n r frm fs (di + 1)
end

def resolveLoop (s : St) (pp : Pos) (pd : Nat) : Nat → Array Pos → Nat → Nat × Array Pos
  | 0, r, _ => (RNONE, r)
  | k + 1, r, i =>
    if i ≥ r.size then (RTRUE, r)
    else
      let pos := r[i]!
      if isStickyB (bsAt s pos) then
        let (v, r) := addBranching s pp pd 4096 r pos
        if v != RTRUE then (v, r) else resolveLoop s pp pd k r (i + 1)
      else resolveLoop s pp pd k r (i + 1)

def resolve (s : St) (pp : Pos) (dir : Nat) (extending : Bool) : Nat × Array Pos :=
  let pd := if extending then dir else opp dir
  let start := if extending then rel pp dir 1 else rel pp dir 2
  if !isPushable (bsAt s start) pd dir then (RFALSE, #[])
  else
    let (v, r) := addBlockLine s pp pd 4096 #[] start pd
    if v != RTRUE then (v, r) else resolveLoop s pp pd 64 r 0

/-! ## HashOrder: Java HashMap iteration order of the pushed positions (minus `removed`); none = treeify (oos) -/
@[inline] def bucket (s : St) (cap : UInt32) (i : Pos) : UInt32 :=
  let n := i.toNat
  let x := UInt32.ofNat (n % BX) + s.ox
  let y := UInt32.ofNat (n / (BX * BZ)) + s.oy
  let z := UInt32.ofNat ((n / BX) % BZ) + s.oz
  let h := (y + z * 31) * 31 + x
  (h ^^^ (h >>> 16)) % cap

def hmIterOrder (s : St) (keys removed : Array Pos) : Option (Array Nat) := Id.run do
  let mut cap : UInt32 := 16
  let mut thr : UInt32 := 12
  let mut size : UInt32 := 0
  for i in [0:keys.size] do
    let mut k := 0
    for j in [0:i] do
      if bucket s cap keys[j]! == bucket s cap keys[i]! then k := k + 1
    let mut c1 := cap
    if k ≥ 8 then
      if cap < 64 then c1 := cap * 2 else return none
    let thr1 := if c1 == cap then thr else thr * (c1 / cap)
    size := size + 1
    if size > thr1 then
      cap := c1 * 2; thr := thr1 * 2
    else
      cap := c1; thr := thr1
  let mut order : Array Nat := #[]
  for i in [0:keys.size] do
    if !removed.contains keys[i]! then order := order.push i
  let c := cap
  return some (order.insertionSort fun a b => bucket s c keys[a]! < bucket s c keys[b]!)

/-! ## Engine primitives -/
def scheduleTick (p : Pos) (t delay : Nat) : M Unit := modify fun s =>
  let acc := !hasTick s p t
  let sub := s.subTick
  if acc then { s with subTick := sub + 1, ticks := s.ticks.push { pos := p, type := t, trigger := s.gameTime + delay, sub } }
  else { s with subTick := sub + 1 }

def blockEvent (p : Pos) (type b0 b1 : Nat) : M Unit := modify fun s =>
  let e : BEv := { pos := p, type, b0, b1 }
  if s.ev.contains e then s else { s with ev := s.ev.push e }

def getBE (p : Pos) : M UInt32 := do
  let id ← rd fun s => s.beAt.getD p.toNat NONE
  if id == NONE then return NONE
  if (← rd fun s => (beOf s id).removed) then
    setBeAt p NONE
    return NONE
  return id

def removeTicker (p : Pos) : M Unit := do
  let w ← rd fun s => s.tkAt.getD p.toNat NONE
  if w != NONE then
    setTkAt p NONE
    modify fun s => { s with wr := s.wr.setIfInBounds w.toNat NONE }

def removeBlockEntity (p : Pos) : M Unit := do
  let id ← rd fun s => s.beAt.getD p.toNat NONE
  if id != NONE then
    setBeAt p NONE
    modBE id fun b => { b with removed := true }
  removeTicker p

def updateTicker (id : UInt32) : M Unit := do
  let be ← rd (beOf · id)
  if TY be.cached == 12 then
    let w ← rd fun s => s.tkAt.getD be.pos.toNat NONE
    if w != NONE then modify fun s => { s with wr := s.wr.setIfInBounds w.toNat id }
    else
      let w ← modifyGet fun s => (UInt32.ofNat s.wr.size, { s with wr := s.wr.push id })
      setTkAt be.pos w
      modify fun s => if s.tickingBE then { s with pendingT := s.pendingT.push w } else { s with tickers := s.tickers.push w }
  else removeTicker be.pos

def newBE (p : Pos) (cached moved : BS) (dir : Nat) (ext src : Bool) : M UInt32 := modifyGet fun s =>
  (UInt32.ofNat s.bes.size,
   { s with bes := s.bes.push { pos := p, cached, moved, dir, extending := ext, source := src } })

def setBlockEntity (id : UInt32) : M Unit := do
  let be ← rd (beOf · id)
  let st ← getB be.pos
  if hasBE st then
    modBE id fun b => { b with cached := st, hasLevel := true, removed := false }
    let prev ← rd fun s => s.beAt.getD be.pos.toNat NONE
    setBeAt be.pos id
    if prev != NONE && prev != id then modBE prev fun b => { b with removed := true }
  updateTicker id

def updateShape (st : BS) (p : Pos) (d : Nat) : M BS := do
  let t := TY st
  if t == 7 then
    if !B1 st && FA st == d && !(← rd (hasTick · p 7)) then scheduleTick p 7 2
    return st
  else if t == 11 then
    if opp d == facing st && !(← rd (headSurvives · st p)) then return AIR else return st
  else if t == 8 then
    if d / 2 == 0 then return NOTE (← rd (noteInstrument · p)) (NOTEV st) (B1 st) else return st
  else return st

def updateFromNeighbourShapes (st : BS) (p : Pos) : M BS := do
  let mut st := st
  for i in [0:6] do st ← updateShape st p (SO i)
  return st

def playNote (st : BS) (p : Pos) : M Unit := do
  if TY st == 8 && (← getB (rel p 1 1)) == AIR then blockEvent p 8 0 0

/-! Queue entries (umflat.c `Upd`): w = kind:2 | a:4 | skip:3 | next:3 | flags:10 | limit:10 -/
@[inline] def UA (w : UInt32) : Nat := ((w >>> 2) &&& 15).toNat
@[inline] def USKIP (w : UInt32) : Nat := ((w >>> 6) &&& 7).toNat
@[inline] def UNEXT (w : UInt32) : Nat := ((w >>> 9) &&& 7).toNat
@[inline] def UFLAGS (w : UInt32) : Nat := ((w >>> 12) &&& 1023).toNat
@[inline] def ULIMIT (w : UInt32) : Nat := ((w >>> 22) &&& 1023).toNat
@[inline] def uSimple (src : Nat) : UInt32 := UInt32.ofNat src <<< 2
/-- skip = 7: none -/
@[inline] def uMulti (blk skip : Nat) : UInt32 :=
  (1 : UInt32) ||| UInt32.ofNat blk <<< 2 ||| UInt32.ofNat skip <<< 6 ||| (if UO 0 == skip then (1 : UInt32) else 0) <<< 9
@[inline] def uShape (dir flags limit : Nat) : UInt32 :=
  (2 : UInt32) ||| UInt32.ofNat dir <<< 2 ||| UInt32.ofNat flags <<< 12 ||| UInt32.ofNat limit <<< 22
@[inline] def clr (flags k : Nat) : Nat := flags - (flags &&& k)

def checkIfExtend (n : Nat) (p : Pos) (st : BS) : M Unit := do
  if n == 0 then oos
  else if TY st == 10 then
    let dir := FA st
    let extended := B1 st
    let ext ← rd (pistonSignal · p dir)
    if ext && !extended then
      let (v, _) ← rd (resolve · p dir true)
      if v == RNONE then oos
      else if v == RTRUE then blockEvent p (btype st) 0 dir
    else if !ext && extended then
      let pp := rel p dir 2
      let m ← getB pp
      let mut ev := 1
      if TY m == 12 && FA m == dir then
        let id ← getBE pp
        if id != NONE then
          let be ← rd (beOf · id)
          let gt ← rd (·.gameTime)
          let h ← rd (·.handling)
          if be.extending && (be.progressO < 1 || gt == be.lastTicked || h) then ev := 2
      blockEvent p (btype st) ev dir

/-! ## Engine (fuelled, like UM.Engine) -/
mutual
def setBlock : Nat → Pos → BS → Nat → Nat → M Bool
  | 0, _, _, _, _ => oos
  | n + 1, p, st, flags, limit => do
    match ← chunkSet n p st flags with
    | none => return false
    | some old =>
      if (← getB p) == st then
        if flags &&& 1 != 0 then updateNeighborsAt n p (btype old)
        if flags &&& 16 == 0 && limit > 0 then updateNeighbourShapes n p (clr flags 33) (limit - 1)
      return true

def chunkSet : Nat → Pos → BS → Nat → M (Option BS)
  | 0, _, _, _ => oos
  | n + 1, p, st, flags => do
    let old ← getB p
    if old == st then return none
    writeCell p st
    let changed := btype old != btype st
    if changed && hasBE old then
      if flags &&& 256 == 0 then
        let id ← getBE p
        if id != NONE then beFinalTick n id
      removeBlockEntity p
    if changed && (flags &&& 1 != 0 || flags &&& 64 != 0) then affectRemoval n old p
    if btype (← getB p) != btype st then return none
    if flags &&& 512 == 0 then onPlace n st p old
    if hasBE st then
      if btype (← getB p) == btype st then
        let id ← getBE p
        if id != NONE then
          modBE id fun b => { b with cached := st }
          updateTicker id
    return some old

def onPlace : Nat → BS → Pos → BS → M Unit
  | 0, _, _, _ => oos
  | n + 1, st, p, old => do
    if TY st == 10 then
      if btype old != btype st then
        if (← getBE p) == NONE then checkIfExtend n p st
    else if TY st == 7 && B1 st then
      if btype old != 7 && !(← rd (hasTick · p 7)) then
        let ns := OBS (FA st) false
        discard <| setBlock n p ns 18 512
        updateNeighborsInFront n p ns

def affectRemoval : Nat → BS → Pos → M Unit
  | 0, _, _ => oos
  | n + 1, st, p => do
    if TY st == 7 && B1 st then
      if (← rd (hasTick · p 7)) then updateNeighborsInFront n p (OBS (FA st) false)
    else if TY st == 11 then
      let bp := rel p (opp (facing st)) 1
      if fittingBase st (← getB bp) then discard <| destroyBlock n bp 512

def neighborChanged : Nat → BS → Pos → Nat → M Unit
  | 0, _, _, _ => oos
  | n + 1, st, p, src => do
    let t := TY st
    if t == 10 then checkIfExtend n p st
    else if t == 11 then
      if (← rd (headSurvives · st p)) then addAndRun n (rel p (opp (facing st)) 1) (uSimple src)
    else if t == 9 then
      let lit := B1 st
      let sig ← rd (hasNeighborSignal · p)
      if lit != sig then
        if lit then scheduleTick p 9 4 else discard <| setBlock n p (LAMP true) 2 512
    else if t == 8 then
      let sig ← rd (hasNeighborSignal · p)
      if sig != B1 st then
        if sig then playNote st p
        discard <| setBlock n p (NOTE (INS st) (NOTEV st) sig) 3 512
    else if t == 13 then
      let sig ← rd (hasNeighborSignal · p)
      if sig != B1 st then discard <| setBlock n p (TRAP (FA st) (B2 st) sig sig) 2 512

def updateOrDestroy : Nat → BS → BS → Pos → Nat → Nat → M Unit
  | 0, _, _, _, _, _ => oos
  | n + 1, old, nw, p, flags, limit => do
    if nw != old then
      if nw == AIR then discard <| destroyBlock n p limit
      else discard <| setBlock n p nw (clr flags 32) limit

def destroyBlock : Nat → Pos → Nat → M Bool
  | 0, _, _ => oos
  | n + 1, p, limit => do
    if (← getB p) == AIR then return false
    setBlock n p AIR 3 limit

def updateNeighborsAt : Nat → Pos → Nat → M Unit
  | 0, _, _ => oos
  | n + 1, p, blk => addAndRun n p (uMulti blk 7)

/-- (Lean passes the new state too; updateShape never reads it) -/
def updateNeighbourShapes : Nat → Pos → Nat → Nat → M Unit
  | 0, _, _, _ => oos
  | n + 1, p, flags, limit => do
    if flags ≥ 1024 || limit ≥ 1024 then abort 254
    else
      for i in [0:6] do
        let d := SO i
        addAndRun n (rel p d 1) (uShape (opp d) flags limit)

def addAndRun : Nat → Pos → UInt32 → M Unit
  | 0, _, _ => oos
  | n + 1, p, w => do
    let running ← rd fun s => s.upCount != 0
    modify fun s => { s with upCount := s.upCount + 1 }
    if running then modify fun s => { s with adP := s.adP.push p, adW := s.adW.push w }
    else
      modify fun s => { s with stP := s.stP.push p, stW := s.stW.push w }
      runUpdates n

def runUpdates : Nat → M Unit
  | 0 => oos
  | n + 1 => do
    if (← rd fun s => s.stP.isEmpty && s.adP.isEmpty) then
      modify fun s => { s with upCount := 0 }
    else
      -- added[0] ends on top
      modify fun s =>
        let ap := s.adP
        let aw := s.adW
        let s := { s with adP := #[], adW := #[] }
        let sp := ap.foldr (fun x a => a.push x) s.stP
        let sw := aw.foldr (fun x a => a.push x) s.stW
        { s with stP := sp, stW := sw, adP := ap.shrink 0, adW := aw.shrink 0 }
      innerRun n
      runUpdates n

def innerRun : Nat → M Unit
  | 0 => oos
  | n + 1 => do
    if (← rd fun s => s.stP.isEmpty) then return
    -- in place: while runNext runs, upCount > 0, so new updates go to `added`, never to the stack
    if !(← runNext n) then
      modify fun s => { s with stP := s.stP.pop, stW := s.stW.pop }
      return
    if (← rd fun s => !s.adP.isEmpty) then return
    innerRun n

def runNext : Nat → M Bool
  | 0 => oos
  | n + 1 => do
    let (p, w) ← rd fun s => (s.stP.getD (s.stP.size - 1) 0, s.stW.getD (s.stW.size - 1) 0)
    let k := w &&& 3
    if k == 0 then
      neighborChanged n (← getB p) p (UA w)
      return false
    else if k == 1 then
      let next := UNEXT w
      let sk := USKIP w
      if next ≥ 6 then return false
      let np := rel p (UO next) 1
      let next := next + 1
      let next := if next < 6 && UO next == sk then next + 1 else next
      modify fun s =>
        { s with stW := s.stW.setIfInBounds (s.stW.size - 1) ((w &&& ~~~((7 : UInt32) <<< 9)) ||| UInt32.ofNat next <<< 9) }
      neighborChanged n (← getB np) np (UA w)
      return next < 6
    else
      let cur ← getB p
      let nw ← updateShape cur p (UA w)
      updateOrDestroy n cur nw p (UFLAGS w) (ULIMIT w)
      return false

def updateNeighborsInFront : Nat → Pos → BS → M Unit
  | 0, _, _ => oos
  | n + 1, p, st => do
    let d := facing st
    let op := rel p (opp d) 1
    addAndRun n op (uSimple 7)
    addAndRun n op (uMulti 7 d)

def beFinalTick : Nat → UInt32 → M Unit
  | 0, _ => oos
  | n + 1, id => do
    let be ← rd (beOf · id)
    if be.hasLevel && be.progressO < 2 then
      modBE id fun b => { b with progress := 2, progressO := 2 }
      removeBlockEntity be.pos
      modBE id fun b => { b with removed := true }
      if TY (← getB be.pos) == 12 then
        let ns ← if be.source then pure AIR else updateFromNeighbourShapes be.moved be.pos
        discard <| setBlock n be.pos ns 3 512
        addAndRun n be.pos (uSimple (btype ns))
end

def moveBlocks : Nat → Pos → Nat → Bool → Bool → M Bool
  | 0, _, _, _, _ => oos
  | n + 1, pistonPos, dir, sticky, extending => do
    let armPos := rel pistonPos dir 1
    if !extending && TY (← getB armPos) == 11 then discard <| setBlock n armPos AIR 276 512
    let (v, push) ← rd (resolve · pistonPos dir extending)
    if v == RNONE then return (← oos)
    if v == RFALSE then return false
    let shapes ← rd fun s => push.map (bsAt s)
    let pushDir := if extending then dir else opp dir
    let mut toUpdate : Array BS := #[]
    let mut removed : Array Pos := #[]
    for k in [0:push.size] do       -- destroy list is always empty (popped never arises)
      let i := push.size - 1 - k
      let pos := push[i]!
      let b ← getB pos
      let dest := rel pos pushDir 1
      removed := removed.push dest
      let actual := MOVING false dir
      discard <| setBlock n dest actual 324 512
      let id ← newBE dest actual shapes[i]! dir extending false
      setBlockEntity id
      toUpdate := toUpdate.push b
    if extending then
      removed := removed.push armPos
      let mp := MOVING sticky dir
      discard <| setBlock n armPos mp 324 512
      let id ← newBE armPos mp (HEAD sticky dir false) dir true true
      setBlockEntity id
    match ← rd (hmIterOrder · push removed) with
    | none => oos
    | some order =>
      for i in order do discard <| setBlock n push[i]! AIR 82 512
      for i in order do updateNeighbourShapes n push[i]! 2 512
      for k in [0:push.size] do
        updateNeighborsAt n push[push.size - 1 - k]! (btype (toUpdate.getD k AIR))
      if extending then updateNeighborsAt n armPos 11
      return true

def triggerEvent : Nat → BS → Pos → Nat → Nat → M Bool
  | 0, _, _, _, _ => oos
  | n + 1, st, p, b0, b1 => do
    if TY st == 10 then
      let sticky := B2 st
      let dir := FA st
      let extendedState := PISTON sticky dir true
      let sig ← rd (pistonSignal · p dir)
      if sig && (b0 == 1 || b0 == 2) then
        discard <| setBlock n p extendedState 2 512
        return false
      if !sig && b0 == 0 then return false
      if b0 == 0 then
        if !(← moveBlocks n p dir sticky true) then return false
        discard <| setBlock n p extendedState 67 512
        return true
      if b0 == 1 || b0 == 2 then
        let id0 ← getBE (rel p dir 1)
        if id0 != NONE then beFinalTick n id0
        let mp := MOVING sticky dir
        discard <| setBlock n p mp 276 512
        let id ← newBE p mp (PISTON sticky ((b1 &&& 7) % 6) false) dir false true
        setBlockEntity id
        updateNeighborsAt n p 12
        updateNeighbourShapes n p 2 512
        if sticky then
          let two := rel p dir 2
          let ms ← getB two
          let mut piece := false
          if TY ms == 12 then
            let j ← getBE two
            if j != NONE then
              let e ← rd (beOf · j)
              if e.dir == dir && e.extending then
                beFinalTick n j
                piece := true
          if !piece then
            if b0 != 1 || ms == AIR || !isPushable ms (opp dir) dir ||
                (pushReaction ms != 0 && btype ms != 10 && btype ms != 14) then
              discard <| setBlock n (rel p dir 1) AIR 3 512
            else discard <| moveBlocks n p dir sticky false
        else discard <| setBlock n (rel p dir 1) AIR 3 512
        return true
      return true
    else if TY st == 8 then return true
    else if TY st == 12 then
      discard <| getBE p
      return false
    else return false

def beTick : Nat → UInt32 → M Unit
  | 0, _ => oos
  | n + 1, id => do
    let gt ← rd (·.gameTime)
    modBE id fun b => { b with lastTicked := gt, progressO := b.progress }
    let be ← rd (beOf · id)
    if be.progressO ≥ 2 then
      removeBlockEntity be.pos
      modBE id fun b => { b with removed := true }
      if TY (← getB be.pos) == 12 then
        let ns ← updateFromNeighbourShapes be.moved be.pos
        if ns == AIR then
          discard <| setBlock n be.pos be.moved 340 512
          updateOrDestroy n be.moved ns be.pos 3 512
        else
          discard <| setBlock n be.pos ns 67 512
          addAndRun n be.pos (uSimple (btype ns))
    else modBE id fun b => { b with progress := min 2 (b.progress + 1) }

def blockTick : Nat → Pos → Nat → M Unit
  | 0, _, _ => oos
  | n + 1, p, t => do
    let st ← getB p
    if btype st != t then return
    if TY st == 7 then
      if B1 st then discard <| setBlock n p (OBS (FA st) false) 2 512
      else
        discard <| setBlock n p (OBS (FA st) true) 2 512
        scheduleTick p 7 2
      updateNeighborsInFront n p st
    else if st == LAMP true then
      if !(← rd (hasNeighborSignal · p)) then discard <| setBlock n p (LAMP false) 2 512

/-! ## Tick -/
def blockTicksPhase (n : Nat) : M Unit := do
  let gt ← rd (·.gameTime)
  let due ← modifyGet fun s =>
    (s.ticks.filter (·.trigger ≤ gt), { s with ticks := s.ticks.filter (·.trigger > gt) })
  if due.any (·.trigger != gt) then oos
  else
    -- stable sort by sub (prio = 0); subs are distinct
    for k in due.qsort (·.sub < ·.sub) do blockTick n k.pos k.type

def runBlockEvents : Nat → M Unit
  | 0 => oos
  | n + 1 => do
    if (← rd (·.ev.isEmpty)) then return
    let e ← modifyGet fun s => (s.ev[0]!, { s with ev := s.ev.eraseIdxIfInBounds 0 })
    let st ← getB e.pos
    if btype st == e.type then discard <| triggerEvent n st e.pos e.b0 e.b1
    runBlockEvents n

def tickBlockEntities (n : Nat) : M Unit := do
  modify fun s => { s with tickingBE := true, tickers := s.tickers ++ s.pendingT, pendingT := #[] }
  let cnt ← rd (·.tickers.size)
  let mut kept := 0
  for i in [0:cnt] do      -- tickers is not appended to while tickingBE
    let w ← rd fun s => s.tickers.getD i NONE
    let id ← rd fun s => s.wr.getD w.toNat NONE
    if id == NONE then continue
    let be ← rd (beOf · id)
    if be.removed then continue
    if be.hasLevel && TY (← getB be.pos) == 12 then beTick n id
    modify fun s => { s with tickers := s.tickers.setIfInBounds kept w }
    kept := kept + 1
  modify fun s => { s with tickers := s.tickers.shrink kept, tickingBE := false }

def serverTick (n : Nat) : M Unit := do
  modify fun s => { s with handling := true, gameTime := s.gameTime + 1 }
  blockTicksPhase n
  runBlockEvents n
  modify fun s => { s with handling := false }
  tickBlockEntities n

/-! ## Pin-hole driver (= BruteMain.simulate / keep / unrank, as in umflat.c) -/
structure Cfg where
  series : Nat
  k : Nat
  newMask : Nat
  lmax : Nat
  tmax : Nat
  y0 : Int
  s1 : Nat

def FUEL : Nat := 64

def St.init : St :=
  { bs := Array.replicate NCELL 0, beAt := Array.replicate NCELL NONE, tkAt := Array.replicate NCELL NONE,
    touched := ⟨Array.replicate NCELL 0⟩, tlist := #[], ox := 0, oy := 0, oz := 0, gameTime := 0, subTick := 0,
    ticks := #[], ev := #[], handling := false, bes := #[], wr := #[], tickers := #[], pendingT := #[],
    tickingBE := false, stP := #[], stW := #[], adP := #[], adW := #[], upCount := 0, ab := 0 }

@[inline] def u32OfInt (i : Int) : UInt32 := UInt32.ofNat (i % 4294967296).toNat

def resetSt (oy : UInt32) : M Unit := modify fun s =>
  let s := s.tlist.foldl (init := s) fun s c =>
    { s with bs := s.bs.set! c.toNat 0, beAt := s.beAt.set! c.toNat NONE, tkAt := s.tkAt.set! c.toNat NONE,
             touched := s.touched.set! c.toNat 0 }
  { s with tlist := #[], ox := u32OfInt (-(BX / 2 : Nat)), oy, oz := u32OfInt (-(BZ / 2 : Nat)), gameTime := 0,
           subTick := 0, ticks := #[], ev := #[], handling := false, bes := #[], wr := #[], tickers := #[],
           pendingT := #[], tickingBE := false, stP := #[], stW := #[], adP := #[], adW := #[], upCount := 0, ab := 0 }

def digitBS (series d : Nat) : BS :=
  if series == 0 then
    match d with | 0 => OBS 0 false | 1 => OBS 1 false | 2 => NOTE 0 0 false | 3 => 2 | 4 => LAMP false | _ => 1
  else
    match d with
    | 0 => OBS 0 false | 1 => OBS 1 false | 2 => PISTON false 1 false | 3 => AIR | 4 => PISTON false 0 false
    | 5 => RSB | _ => NOTE 0 0 false

/-- the column cell (0, y0, 0): box centre -/
def COL : Pos := UInt32.ofNat (((BY / 2) * BZ + BZ / 2) * BX + BX / 2)

/-- Repeat detection (BruteMain.simulate): exact equality of (non-air cells relative to the min corner with the live
BE's (progress, dir, extending); pending ticks in list order relative to the min corner and to gameTime).
Cells unsorted: an order-independent hash is the pre-filter, then exact set comparison. -/
structure Snap where
  h : UInt64
  base : Nat
  nc : Nat
  cells : Array UInt32     -- (rel. position, block, BE data) triples
  ticks : Array UInt32     -- (rel. position | type, dt) pairs

@[inline] def mix64 (h v : UInt64) : UInt64 := (h ^^^ v) * 1099511628211
@[inline] def relKey (x y z bx byy bz : Nat) : UInt32 :=
  UInt32.ofNat (x + 16 - bx) ||| UInt32.ofNat (y + 256 - byy) <<< 5 ||| UInt32.ofNat (z + 16 - bz) <<< 15

def snap (s : St) : Snap := Id.run do
  let mut bx := BX; let mut byy := BY; let mut bz := BZ
  for c in s.tlist do
    if bsAt s c != AIR then
      let i := c.toNat
      bx := min bx (i % BX); byy := min byy (i / (BX * BZ)); bz := min bz ((i / BX) % BZ)
  let mut cells : Array UInt32 := #[]
  let mut h : UInt64 := 0
  for c in s.tlist do
    let b := bsAt s c
    if b != AIR then
      let i := c.toNat
      let key := relKey (i % BX) (i / (BX * BZ)) ((i / BX) % BZ) bx byy bz
      let id := s.beAt.getD i NONE
      let bev : UInt32 :=
        if id != NONE && !(beOf s id).removed then
          let be := beOf s id
          UInt32.ofNat be.progress ||| UInt32.ofNat be.dir <<< 4 ||| (if be.extending then 256 else 0)
        else NONE
      cells := (cells.push key).push b |>.push bev
      h := h + mix64 (mix64 (mix64 14695981039346656037 key.toUInt64) b.toUInt64) bev.toUInt64
  let mut ticks : Array UInt32 := #[]
  for k in s.ticks do
    let i := k.pos.toNat
    let key := relKey (i % BX) (i / (BX * BZ)) ((i / BX) % BZ) bx byy bz ||| UInt32.ofNat k.type <<< 24
    let dt := UInt32.ofNat (k.trigger + 1048576 - s.gameTime)
    ticks := (ticks.push key).push dt
    h := mix64 (mix64 h key.toUInt64) dt.toUInt64
  return { h, base := bx + 256 * byy + 65536 * bz, nc := cells.size / 3, cells, ticks }

/-- Lean: !a.cells.isEmpty && so.cells == a.cells && so.ticks == a.ticks -/
def snapEq (a o : Snap) : Bool := Id.run do
  if a.nc != o.nc || a.nc == 0 || a.ticks != o.ticks then return false
  for i in [0:a.nc] do
    let mut f := false
    for j in [0:o.nc] do
      if !f && o.cells[3 * j]! == a.cells[3 * i]! && o.cells[3 * j + 1]! == a.cells[3 * i + 1]! &&
          o.cells[3 * j + 2]! == a.cells[3 * i + 2]! then f := true
    if !f then return false
  return true

def startSim (c : Cfg) (ds : Array Nat) : M Unit := do
  resetSt (u32OfInt (c.y0 - (BY / 2 : Nat)))
  writeCell COL (PISTON false 1 false)
  writeCell (rel COL 1 1) (PISTON true 0 false)
  for i in [0:ds.size] do
    let b := digitBS c.series ds[i]!
    if b != AIR then writeCell (rel COL 1 (2 + i)) b
  let trig := rel COL 0 1
  discard <| touch trig                       -- trig is a candidate cell from the start (`init`)
  if (← rd (·.ab)) != 0 then return
  discard <| setBlock FUEL trig RSB 3 512     -- poke
  if (← rd (·.ab)) != 0 then return
  serverTick FUEL
  if (← rd (·.ab)) != 0 then return
  discard <| setBlock FUEL trig AIR 3 512     -- poke air

/-- outcome byte and the final n (gt count) -/
def simulate (c : Cfg) (ds : Array Nat) : M (Nat × Nat) := do
  startSim c ds
  let ab ← rd (·.ab)
  if ab != 0 then return (ab, 1)
  let mut n := 1
  let mut hist : Array Snap := #[]
  for _ in [0:c.tmax] do
    if (← rd fun s => s.ticks.isEmpty && s.ev.isEmpty && s.tickers.isEmpty && s.pendingT.isEmpty) then
      return (if n ≤ 239 then n else 240, n)
    if (← rd (·.ev.isEmpty)) then
      let a ← rd snap
      for o in hist do
        if o.h == a.h && snapEq a o then return (if o.base == a.base then 251 else 250, n)
      hist := hist.push a
    serverTick FUEL
    let ab ← rd (·.ab)
    if ab != 0 then return (ab, n)
    n := n + 1
  return (252, n)

def keepT (c : Cfg) (d : Array Nat) : Bool := Id.run do
  let L := d.size
  if !d.any (fun x => (c.newMask >>> x) % 2 == 1) then return false
  let isAir := fun x => c.series == 1 && x == 3
  let isPU := fun x => c.series == 1 && x == 2
  let isPD := fun x => c.series == 1 && x == 4
  if c.series == 0 && c.s1 != 0 then
    let d0 := d.getD 0 99
    let d1 := d.getD 1 99
    let cond := d0 == 2 || d0 == 4 || d0 == 5
    if !(d0 == 1 || (cond && d1 == 1)) then return false
  if isAir d[L - 1]! then return false
  let i0 := (d.findIdx? isAir).getD L
  if 1 + i0 > 12 then return false
  for i in [0:L] do
    if isAir d[i]! then
      if !((i ≥ 1 && isPU d[i - 1]!) || (i + 1 < L && isPD d[i + 1]!)) then return false
  for i in [0:L] do
    if !isAir d[i]! then
      let mut ok := decide (i + 2 ≤ 12)
      for j in [0:L] do
        if j < i && isPU d[j]! && i - j ≤ 12 then ok := true
        if j > i && isPD d[j]! && j - i ≤ 12 then ok := true
      if !ok then return false
  return true

def unrank (k idx : Nat) : Array Nat := Id.run do
  let mut rem := idx
  let mut L := 1
  while rem ≥ k ^ L do
    rem := rem - k ^ L
    L := L + 1
  let mut d : Array Nat := #[]
  for _ in [0:L] do
    d := d.push (rem % k)
    rem := rem / k
  return d

end UM.Flat
