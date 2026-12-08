/- umbrute: batch worker of the pin-hole-1 vertical brute force (Proof_projects.txt, part 3), driven by
   `ai/testing/pinhole/pinhole.py`. Not part of the proofs.

   World: a 1-block column at x=z=0. y0 = P0 (piston facing up), y0+1 = S1 (sticky piston facing down), then the tower
   d[0..L-1] at y = y0+2+i. Trigger = a redstone block placed at y0-1 before tick 1 and removed right after tick 1
   (a 1 gt pulse under P0).

   argv: series(0 = A, 1 = B, 2 = C) k newmask lmax tmax y0 [s1prune = 1 | 0 [fixlen]]
     series A digits: 0 observer-down 1 observer-up 2 note block 3 glass 4 lamp 5 sandstone
     series B digits: 0 observer-down 1 observer-up 2 piston-up 3 air 4 piston-down 5 redstone block 6 note block
     series C digits: `seriesC` below (45 blocks, no air); fixlen n: exactly n blocks
   An attempt = a tower of length 1..lmax over digits 0..k-1 containing at least one digit of `newmask`.
   Raw index of a tower = (sum of k^l for l < L) + sum_i d[i] k^i   (little endian, d[0] = lowest block).

   stdin commands (one per line), stdout answers:
     J lo hi     -> `S idx code gt digits info` lines (notable results), then `R lo hi ms nsim tokens`
                    tokens = RLE of one byte per raw index in [lo,hi): `hh` or `hhxN` (hex byte, N times); the byte is
                    0..239 dead (steady state, nothing pending) after that many gt, 240 dead after >= 240 gt,
                    250 flying machine (state repeats shifted), 251 state repeats in place (never dies; no `S` line, too many),
                    252 undecided after tmax gt, 253 out-of-scope flag of the model, 255 not simulated (pruned).
     E seed n    -> `E n pass ns`: n random raw indices, how many pass the pruning filter, filter ns per index
     B seed n    -> `B done ms`: simulate n random unpruned attempts (timing only)
     Q           -> exit -/
import UM.Tick
import UM.Flying
import Std.Data.HashMap
import Std.Data.HashSet
open UM

def nF : Nat := 64

instance : Hashable Pos := ⟨fun p => mixHash (hash p.x) (mixHash (hash p.y) (hash p.z))⟩


structure Cfg where
  series : Nat
  k : Nat
  newMask : Nat
  lmax : Nat
  tmax : Nat
  y0 : Int
  s1 : Bool := true   -- series A: skip towers where S1 can never be powered (see `keep`)
  fixLen : Nat := 0   -- series C runs: 0 = towers of length 1..lmax; n > 0 = exactly n blocks (index = base-k digits only, k^n indices)

/-! ### snapshots (same notion as umsearch: cells normalised to the min corner, live moving data, pending ticks) -/

def posLt (a b : Pos) : Bool := a.x < b.x || (a.x == b.x && (a.y < b.y || (a.y == b.y && a.z < b.z)))

def beAtS (s : St) (p : Pos) : Option BE :=
  match s.beMap p with
  | some id => if s.bes[id]!.removed then none else some s.bes[id]!
  | none => none

structure Snap where
  base : Pos
  cells : List (Pos × BS × Option (Nat × Dir × Bool))
  ticks : List (Pos × BType × Int)
  deriving BEq, Inhabited

def rel0 (b p : Pos) : Pos := ⟨p.x - b.x, p.y - b.y, p.z - b.z⟩

def snap (s : St) (cands : List Pos) : Snap :=
  let ws := cands.filter fun p => !(s.get p).isAir
  let ws := ws.mergeSort fun a b => posLt a b
  let base : Pos := match ws with
    | [] => ⟨0, 0, 0⟩
    | h :: t => t.foldl (fun (m : Pos) p => ⟨min m.x p.x, min m.y p.y, min m.z p.z⟩) h
  { base,
    cells := ws.map fun p => (rel0 base p, s.get p, (beAtS s p).map fun b => (b.progress, b.dir, b.extending)),
    ticks := s.ticks.map fun t => (rel0 base t.pos, t.type, t.trigger - s.gameTime) }

def dirN : Dir → Nat | .down => 0 | .up => 1 | .north => 2 | .south => 3 | .west => 4 | .east => 5

/-- only a pre-filter for equality (collisions are harmless: equal hashes are re-checked with `==`). -/
def bsKey : BS → Nat
  | .air => 0 | .sandstone => 1 | .glass => 2 | .redstoneBlock => 3 | .slime => 4 | .honey => 5
  | .observer f p => 8 + 2 * dirN f + (if p then 1 else 0)
  | .noteBlock _ n p => 40 + 2 * n + (if p then 1 else 0)
  | .lamp l => 200 + (if l then 1 else 0)
  | .piston s f e => 210 + 12 * (if s then 1 else 0) + 2 * dirN f + (if e then 1 else 0)
  | .head s f sh => 240 + 12 * (if s then 1 else 0) + 2 * dirN f + (if sh then 1 else 0)
  | .moving s f => 270 + 6 * (if s then 1 else 0) + dirN f
  | _ => 999

def mix (h : UInt64) (v : Nat) : UInt64 := (h ^^^ UInt64.ofNat v) * 1099511628211

def hashSnap (sn : Snap) : UInt64 := Id.run do
  let mut h : UInt64 := 14695981039346656037
  for (p, b, m) in sn.cells do
    h := mix h (p.x.toNat + 64 * p.y.toNat + 4096 * p.z.toNat + 262144 * bsKey b)
    match m with
    | some (pr, d, e) => h := mix h (1 + pr + 8 * dirN d + (if e then 64 else 0))
    | none => pure ()
  for (p, _, dt) in sn.ticks do
    h := mix h (p.x.toNat + 64 * p.y.toNat + 4096 * p.z.toNat + 262144 * dt.toNat)
  return h

/-- translation-invariant hash of the live state, no allocation, no sorting (order-independent sum of cell hashes).
    Only a pre-filter: a hit is verified with the exact `snap` equality. -/
def fastHash (s : St) (cands : Std.HashSet Pos) : UInt64 := Id.run do
  let mut mx : Int := 1000000000
  let mut my : Int := 1000000000
  let mut mz : Int := 1000000000
  let mut any := false
  for p in cands do
    if !(s.get p).isAir then
      any := true
      if p.x < mx then mx := p.x
      if p.y < my then my := p.y
      if p.z < mz then mz := p.z
  if !any then return 0
  let mut h : UInt64 := 0
  for p in cands do
    let b := s.get p
    if !b.isAir then
      let mut v := mix 14695981039346656037 ((p.x - mx).toNat + 64 * (p.y - my).toNat + 4096 * (p.z - mz).toNat + 262144 * bsKey b)
      if b.btype == .moving then
        match beAtS s p with
        | some be => v := mix v (1 + be.progress + 8 * dirN be.dir + (if be.extending then 64 else 0))
        | none => pure ()
      h := h + v
  for t in s.ticks do
    h := h + mix 7 ((t.pos.x - mx).toNat + 64 * (t.pos.y - my).toNat + 4096 * (t.pos.z - mz).toNat + 262144 * (t.trigger - s.gameTime).toNat)
  return h

/-! ### the world of a tower -/

/-- series C (2): every block of the engine in every orientation, no air (digits = alphabet C of problem/pinhole_c) -/
def seriesC : Array BS :=
  let h : List Dir := [.north, .east, .south, .west]
  let six : List Dir := [.north, .east, .south, .west, .up, .down]
  (#[BS.sandstone, .glass, .redstoneBlock, .slime, .honey, .noteBlock .harp 0 false, .lamp false]
    ++ (h.map fun f => BS.terracotta f).toArray
    ++ (six.map fun f => BS.observer f false).toArray
    ++ (six.map fun f => BS.piston false f false).toArray
    ++ (six.map fun f => BS.piston true f false).toArray
    ++ (h.flatMap fun f => [false, true].flatMap fun top => [false, true].map fun o => BS.trapdoor f top o false).toArray)

def digitBS (series d : Nat) : BS :=
  if series == 2 then seriesC[d]!
  else if series == 0 then
    match d with
    | 0 => .observer .down false | 1 => .observer .up false | 2 => .noteBlock .harp 0 false
    | 3 => .glass | 4 => .lamp false | _ => .sandstone
  else
    match d with
    | 0 => .observer .down false | 1 => .observer .up false | 2 => .piston false .up false
    | 3 => .air | 4 => .piston false .down false | 5 => .redstoneBlock | _ => .noteBlock .harp 0 false

def mkWorld (c : Cfg) (d : Array Nat) (L : Nat) : List (Pos × BS) :=
  let col : Int → Pos := fun y => ⟨0, y, 0⟩
  let base : List (Pos × BS) := [(col c.y0, .piston false .up false), (col (c.y0 + 1), .piston true .down false)]
  base ++ (List.range L).filterMap fun (i : Nat) =>
    let b := digitBS c.series d[i]!
    if b.isAir then none else some (col (c.y0 + 2 + (i : Int)), b)

/-! ### one attempt -/

/-- Driver-side speed-up, same idea as `umtest`'s scanBox: the ghost log is write-only for the engine, so after every tick
    collect the cells written (the log says old and new value), drop the log, and flatten the layered closures
    `world` / `beMap` / `tickerAt` (each write adds a layer, so every lookup would cost the number of writes so far)
    into HashMap lookups. `beMap` / `tickerAt` are only rebuilt when a moving block or block entity appeared/disappeared.
    Equal to the original functions: only cells in `cs` (initial blocks + every written cell) can differ from the default. -/
structure Flat where
  cs : Std.HashSet Pos
  mw : Std.HashMap Pos BS
  zt : Nat
  s1w : Nat := 0   -- number of times P0 becomes extended (rule check: a flying machine extends P0 again and again)

def absorb (s : St) (f : Flat) : St × Flat := Id.run do
  let mut cs := f.cs
  let mut mw := f.mw
  let mut need := false
  let mut s1w := f.s1w
  for e in s.log.reverse do
    match e with
    | .write p o n _ =>
      cs := cs.insert p
      mw := mw.insert p n
      match n with
      | .piston false .up true => s1w := s1w + 1
      | _ => pure ()
      if o.btype == .moving || n.btype == .moving then need := true
    | .newBE _ => need := true
    | _ => pure ()
  let zt := f.zt + zeroTicks s
  let mut s := { s with log := [], world := fun p => mw.getD p .air }
  if need then
    let ps := cs.toList
    let mb : Std.HashMap Pos (Option Nat) := ps.foldl (fun m p => m.insert p (s.beMap p)) {}
    let mt : Std.HashMap Pos (Option Nat) := ps.foldl (fun m p => m.insert p (s.tickerAt p)) {}
    s := { s with beMap := fun p => mb.getD p none, tickerAt := fun p => mt.getD p none }
  return (s, { cs, mw, zt, s1w })

/-- (code, gt, info). See the header for the codes. mode 0 = normal, 1 = no repeat detection (profiling). -/
def simulate (c : Cfg) (l : List (Pos × BS)) (mode : Nat := 0) : Nat × Nat × String := Id.run do
  -- mode 2: the info string is the number of P0 extensions seen (rule check, full detection)
  let trig : Pos := ⟨0, c.y0 - 1, 0⟩
  let init := trig :: l.map (·.1)
  let mut fl : Flat := { cs := Std.HashSet.ofList init, mw := (St.ofList l).world |> fun w => init.foldl (fun m p => m.insert p (w p)) {}, zt := 0 }
  let mut s := ((poke nF trig .redstoneBlock).run (St.ofList l)).2
  s := ((serverTick nF).run s).2
  s := ((poke nF trig .air).run s).2          -- the 1 gt pulse is over
  (s, fl) := absorb s fl
  let mut n := 1
  let mut hist : Array (Nat × UInt64 × St) := #[]
  for _ in [0:c.tmax] do
    if s.oos.isSome then return (253, n, s!"{s.oos.getD ""}")
    if s.ticks.isEmpty && s.events.isEmpty && s.tickers.isEmpty && s.pendingT.isEmpty then
      return (if n ≤ 239 then n else 240, n, if mode == 2 then toString fl.s1w else "")
    if mode != 1 && s.events.isEmpty then
      let h := fastHash s fl.cs
      let mut sn : Option Snap := none   -- exact snapshot of the current state, built only when a hash matches
      for (t0, h0, o) in hist do
        if h0 == h then
          let cl := fl.cs.toList
          let a := sn.getD (snap s cl)
          sn := some a
          let so := snap o cl
          if !a.cells.isEmpty && so.cells == a.cells && so.ticks == a.ticks then
            let v := rel0 so.base a.base
            if v == ⟨0, 0, 0⟩ then return (251, n, if mode == 2 then toString fl.s1w else s!"p={n - t0} t0={t0}")
            return (250, n, if mode == 2 then toString fl.s1w else s!"p={n - t0} t0={t0} v={v.x},{v.y},{v.z} zt={fl.zt}")
      hist := hist.push (n, h, s)
    s := ((serverTick nF).run s).2
    (s, fl) := absorb s fl
    n := n + 1
  return (252, n, if mode == 2 then toString fl.s1w else "")

/-! ### pruning filter (optimizations 1 and 2 of Proof_projects.txt; hypothesis [H], see pinhole/README.md) -/

def isAir (c : Cfg) (d : Nat) : Bool := c.series == 1 && d == 3
def isPu (c : Cfg) (d : Nat) : Bool := c.series == 1 && d == 2
def isPd (c : Cfg) (d : Nat) : Bool := c.series == 1 && d == 4

/-- tower d[0..L-1] (L ≥ 1) kept for simulation? -/
def keep (c : Cfg) (d : Array Nat) (L : Nat) : Bool := Id.run do
  -- must contain a digit of the run's new blocks (does not repeat the previous run)
  let mut hasNew := false
  for i in [0:L] do
    if (c.newMask >>> d[i]!) &&& 1 == 1 then hasNew := true
  if !hasNew then return false
  -- series A (no pistons in the tower, no air). A flying machine must move for ever; the only piston that pushes up is P0
  -- (S1 faces down and can only shuffle P0), and P0 is a one-shot unless it is powered again. The trigger is gone, the cells
  -- beside/below P0 stay empty, so P0 can only be powered by quasi-connectivity (`pistonSignal`: the cells around the block
  -- above P0), and that reads d0 (UP direction) exactly when S1 sits right above P0: an observer facing up at d0, or a
  -- conductor (note block, lamp, sandstone) at d0 hard-powered by an observer facing up at d1. Without that, P0 extends once
  -- and the machine stops. [H] (checked against the engine on pruned towers: `C` command, 0 violations)
  if c.series == 0 && c.s1 then
    let dg := fun (i : Nat) => if i < L then d[i]! else 99
    let cond := fun (x : Nat) => x == 2 || x == 4 || x == 5
    if !(dg 0 == 1 || (cond (dg 0) && dg 1 == 1)) then return false
  -- a trailing air is the same machine as the shorter tower
  if isAir c d[L-1]! then return false
  -- P0 pushes S1 + the blocks above it up to the first air: at most 12 (otherwise P0 can never extend, nothing moves)
  let mut i0 := L
  for i in [0:L] do
    if i0 == L && isAir c d[i]! then i0 := i
  if 1 + i0 > 12 then return false
  -- opt 1: every air gap needs a piston facing into it (up-piston just below, or down-piston just above)
  for i in [0:L] do
    if isAir c d[i]! then
      let ok := (decide (i ≥ 1) && isPu c d[i-1]!) || (decide (i + 1 < L) && isPd c d[i+1]!)
      if !ok then return false
  -- opt 2: every block must be reachable by a push: within 12 above an up-piston (P0 at y0 included),
  -- or within 12 below a down-piston
  for i in [0:L] do
    if !isAir c d[i]! then
      let mut ok : Bool := decide (i + 2 ≤ 12)
      for j in [0:L] do
        if decide (j < i) && isPu c d[j]! && decide (i - j ≤ 12) then ok := true
        if decide (j > i) && isPd c d[j]! && decide (j - i ≤ 12) then ok := true
      if !ok then return false
  return true

def pw (k : Nat) (e : Nat) : Nat := k ^ e

def rawTotal (c : Cfg) : Nat := if c.fixLen > 0 then pw c.k c.fixLen else (List.range c.lmax).foldl (fun a l => a + pw c.k (l + 1)) 0

/-- raw index -> (L, digits). -/
def unrank (c : Cfg) (idx : Nat) : Nat × Array Nat := Id.run do
  let mut rem := idx
  let mut L := if c.fixLen > 0 then c.fixLen else 1
  while c.fixLen == 0 && rem ≥ pw c.k L do
    rem := rem - pw c.k L
    L := L + 1
  let mut d : Array Nat := Array.replicate L 0
  for i in [0:L] do
    d := d.set! i (rem % c.k)
    rem := rem / c.k
  return (L, d)

def hex2 (v : Nat) : String :=
  let h := "0123456789abcdef".toList
  String.ofList [h[v / 16]!, h[v % 16]!]

def digStr (d : Array Nat) (L : Nat) : String :=
  String.ofList ((List.range L).map fun i => Char.ofNat (48 + d[i]!))

structure Rle where
  cur : Nat := 256
  cnt : Nat := 0
  out : String := ""

def Rle.flush (r : Rle) : Rle :=
  if r.cnt == 0 then r
  else { r with out := r.out ++ hex2 r.cur ++ (if r.cnt > 1 then "x" ++ toString r.cnt else "") ++ " ", cnt := 0 }

def Rle.add (r : Rle) (v : Nat) : Rle :=
  if v == r.cur then { r with cnt := r.cnt + 1 }
  else let r := r.flush; { r with cur := v, cnt := 1 }

def nextRand (x : UInt64) : UInt64 :=
  let x := x ^^^ (x <<< 13)
  let x := x ^^^ (x >>> 7)
  x ^^^ (x <<< 17)

def doJob (c : Cfg) (lo hi : Nat) : IO Unit := do
  let t0 ← IO.monoMsNow
  let out ← IO.getStdout
  let mut rle : Rle := {}
  let mut nsim := 0
  for idx in [lo:hi] do
    let (L, d) := unrank c idx
    if !keep c d L then
      rle := rle.add 255
    else
      nsim := nsim + 1
      let (code, gt, info) := simulate c (mkWorld c d L)
      rle := rle.add code
      if code ≥ 240 && code != 251 then   -- loops in place are half of all attempts: only the chunk byte is kept
        out.putStrLn s!"S {idx} {code} {gt} {digStr d L} {info}"
  let t1 ← IO.monoMsNow
  out.putStrLn s!"R {lo} {hi} {t1 - t0} {nsim} {(rle.flush).out}"
  out.flush

def doEst (c : Cfg) (seed n : Nat) : IO Unit := do
  let tot := rawTotal c
  let mut x : UInt64 := UInt64.ofNat (seed + 88172645463325252)
  let mut pass := 0
  let t0 ← IO.monoNanosNow
  for _ in [0:n] do
    x := nextRand x
    let (L, d) := unrank c (x.toNat % tot)
    if keep c d L then pass := pass + 1
  let t1 ← IO.monoNanosNow
  let out ← IO.getStdout
  out.putStrLn s!"E {n} {pass} {(t1 - t0) / (max n 1)}"
  out.flush

def doBench (c : Cfg) (seed n : Nat) : IO Unit := do
  let tot := rawTotal c
  let mut x : UInt64 := UInt64.ofNat (seed + 88172645463325252)
  let mut done := 0
  let mut tries := 0
  let mut acc := 0
  let t0 ← IO.monoMsNow
  while done < n && tries < 100000000 do
    x := nextRand x
    tries := tries + 1
    let (L, d) := unrank c (x.toNat % tot)
    if keep c d L then
      let (code, gt, _) := simulate c (mkWorld c d L)
      acc := acc + code + gt          -- keeps the simulation alive (the compiler drops unused pure results)
      done := done + 1
  let t1 ← IO.monoMsNow
  let out ← IO.getStdout
  out.putStrLn s!"B {done} {t1 - t0} {acc}"
  out.flush

/-- profiling: P lo hi -> `P ms-full ms-engine-only ticks`: the same attempts, once normally, once with the tick count
    of the first pass but no repeat detection (engine + absorb only). -/
def doProf (c : Cfg) (lo hi : Nat) : IO Unit := do
  let mut gts : Array Nat := #[]
  let mut ws : Array (List (Pos × BS)) := #[]
  for idx in [lo:hi] do
    let (L, d) := unrank c idx
    if keep c d L then ws := ws.push (mkWorld c d L)
  let t0 ← IO.monoMsNow
  let mut acc := 0
  for w in ws do
    let (code, gt, _) := simulate c w
    gts := gts.push gt; acc := acc + code
  let t1 ← IO.monoMsNow
  let mut ticks := 0
  for i in [0:ws.size] do
    let (_, gt, _) := simulate { c with tmax := gts[i]! - 1 } ws[i]! 1
    ticks := ticks + gt; acc := acc + gt
  let t2 ← IO.monoMsNow
  IO.println s!"P {t1 - t0} {t2 - t1} {ticks} {acc}"
  (← IO.getStdout).flush

/-- C lo hi: among towers that the series-A rule prunes, how many extend P0 more than once (must be 0) -> `C tested violations control ..` -/
def doCheck (c : Cfg) (lo hi : Nat) : IO Unit := do
  let mut tested := 0
  let mut bad := 0
  let mut ctrl := 0
  let mut ctrlS1 := 0
  let off := { c with s1 := false }
  for idx in [lo:hi] do
    let (L, d) := unrank c idx
    if keep off d L && !keep c d L then
      tested := tested + 1
      let (_, _, info) := simulate c (mkWorld c d L) 2
      if info.toNat! > 1 then
        bad := bad + 1
        IO.println s!"VIOLATION {idx} {digStr d L} {info}"
    else if keep c d L then
      ctrl := ctrl + 1
      let (_, _, info) := simulate c (mkWorld c d L) 2
      if info.toNat! > 1 then ctrlS1 := ctrlS1 + 1
  IO.println s!"C {tested} {bad} control {ctrl} with-S1-extension {ctrlS1}"
  (← IO.getStdout).flush

def main (args : List String) : IO UInt32 := do
  match args with
  | a :: b :: m :: l :: t :: y :: more =>
    let c : Cfg := { series := a.toNat!, k := b.toNat!, newMask := m.toNat!, lmax := l.toNat!, tmax := t.toNat!, y0 := y.toInt!,
                     s1 := more.head? != some "0", fixLen := (more.getD 1 "0").toNat! }
    let stdin ← IO.getStdin
    repeat
      let line ← stdin.getLine
      if line.isEmpty then break
      match (line.trimAscii.toString.splitOn " ") with
      | ["J", lo, hi] => doJob c lo.toNat! hi.toNat!
      | ["E", s, n] => doEst c s.toNat! n.toNat!
      | ["B", s, n] => doBench c s.toNat! n.toNat!
      | ["P", a, b] => doProf c a.toNat! b.toNat!
      | ["C", a, b] => doCheck c a.toNat! b.toNat!
      | ["Q"] => break
      | _ => IO.println s!"ERR bad command {line.trimAscii.toString}"; (← IO.getStdout).flush
    return 0
  | _ =>
    IO.eprintln "usage: umbrute series k newmask lmax tmax y0   (commands on stdin)"
    return 2
