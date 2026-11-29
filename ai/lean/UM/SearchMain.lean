/- umsearch X Y Z maxSlime W w Tmax : exhaustive search for small flying machines with EXACTLY 2 pistons and 1 power
   source (observer, fired; or redstone block, placed as the trigger), plus up to maxSlime slime blocks, all in the box
   [0,X) × [0,Y) × [0,Z), face-connected. Worker w of W handles the configurations with index % W = w.
   A run reports a state repeating shifted by v ≠ 0 (world incl. moving blocks + their progress, pending ticks
   relative to now, no queued events), with its 0-tick count and out-of-scope flag. -/
import UM.Tick
import UM.Flying
open UM

def nF : Nat := 64

def posLt (a b : Pos) : Bool := a.x < b.x || (a.x == b.x && (a.y < b.y || (a.y == b.y && a.z < b.z)))

def boxCells (X Y Z : Nat) : List Pos :=
  (List.range X).flatMap fun (x : Nat) => (List.range Y).flatMap fun (y : Nat) =>
    (List.range Z).map fun (z : Nat) => (⟨(x : Int), (y : Int), (z : Int)⟩ : Pos)

def adj (a b : Pos) : Bool := (a.x - b.x).natAbs + (a.y - b.y).natAbs + (a.z - b.z).natAbs == 1

def connected (cs : List Pos) : Bool := Id.run do
  match cs with
  | [] => return true
  | c :: _ =>
    let mut seen : List Pos := [c]
    let mut front : List Pos := [c]
    for _ in [0:cs.length] do
      let nxt := cs.filter fun q => !seen.contains q && front.any (adj q)
      seen := seen ++ nxt
      front := nxt
    return seen.length == cs.length

def subsetsUpTo {α} : Nat → List α → List (List α)
  | _, [] => [[]]
  | 0, _ => [[]]
  | k+1, x :: xs => (subsetsUpTo (k+1) xs) ++ (subsetsUpTo k xs).map (x :: ·)

def beAtS (s : St) (p : Pos) : Option BE :=
  match s.beMap p with
  | some id => if s.bes[id]!.removed then none else some s.bes[id]!
  | none => none

/-- snapshot: world cells (normalized to the min corner), live moving data, pending ticks relative to now. -/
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

def written (s : St) : List Pos := s.log.filterMap fun e => match e with | .write p _ _ _ => some p | _ => none

/-- run a world for at most Tmax ticks; some (t1, t2, v, zt, oos) when a state repeats shifted. -/
def runOne (l : List (Pos × BS)) (pre : M Unit) (Tmax : Nat) : Option (Nat × Nat × Pos × Nat × Bool) := Id.run do
  let mut s := ((pre).run (St.ofList l)).2
  let init := l.map (·.1)
  let mut hist : Array Snap := #[]
  for t in [0:Tmax + 1] do
    let cands := (init ++ written s).eraseDups
    let sn := snap s cands
    if t ≥ 1 && s.events.isEmpty then
      for i in [1:hist.size] do
        let o := hist[i]!
        if o.cells == sn.cells && o.ticks == sn.ticks && !(o.base == sn.base) && !sn.cells.isEmpty then
          return some (i, t, rel0 o.base sn.base, zeroTicks s, s.oos.isSome)
    hist := hist.push sn
    if s.oos.isSome then return none
    if t ≥ 1 && s.ticks.isEmpty && s.events.isEmpty && s.tickers.isEmpty && s.pendingT.isEmpty then return none
    s := ((serverTick nF).run s).2
  return none

def pistons : List BS :=
  [false, true].flatMap fun sk => Dir.values.map fun f => BS.piston sk f false

def bsS (b : BS) : String := toString (repr b)

def main (args : List String) : IO UInt32 := do
  let a := args.toArray.map String.toNat!
  let (X, Y, Z, maxSlime, W, w, Tmax) := (a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!)
  let cells := boxCells X Y Z
  let mut idx := 0
  let mut found := 0
  let mut tried := 0
  for i in [0:cells.length] do
    for j in [i+1:cells.length] do
      let ci := cells[i]!; let cj := cells[j]!
      for bi in pistons do
        for bj in pistons do
          for k in [0:cells.length] do
            if k == i || k == j then continue
            let ck := cells[k]!
            let rest := cells.filter fun c => c != ci && c != cj && c != ck
            for src in (Dir.values.map fun f => some (BS.observer f false)) ++ [none] do
              for sl in subsetsUpTo maxSlime rest do
                idx := idx + 1
                if idx % W != w then continue
                if !connected ([ci, cj, ck] ++ sl) then continue
                tried := tried + 1
                let base : List (Pos × BS) := [(ci, bi), (cj, bj)] ++ sl.map (·, BS.slime)
                let (l, pre) : List (Pos × BS) × M Unit := match src with
                  | some ob => (base ++ [(ck, ob)], scheduleTick ck .observer 2)
                  | none => (base, discard <| setBlock nF .removeBlock ck .redstoneBlock 3 512)
                match runOne l pre Tmax with
                | some (t1, t2, v, zt, oos) =>
                  found := found + 1
                  let srcS := match src with | some ob => bsS ob | none => "redstoneBlock(placed)"
                  let blocks := " ; ".intercalate (base.map fun (p, b) => s!"{p.x} {p.y} {p.z} {bsS b}")
                  IO.println (s!"FOUND t1={t1} t2={t2} v=({v.x},{v.y},{v.z}) zt={zt} oos={oos} | src {ck.x} {ck.y} {ck.z} {srcS} | " ++ blocks)
                  (← IO.getStdout).flush
                | none => pure ()
  IO.println s!"DONE worker {w}/{W}: tried {tried} connected configs, found {found}"
  return 0
