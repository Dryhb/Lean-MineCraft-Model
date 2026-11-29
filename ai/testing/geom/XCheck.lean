import UM.Tick
open UM
/- Static cross-check driver (run: lake env lean --run XCheck.lean < worlds.txt).
   Input line: "x0 y0 z0 x1 y1 z1 | x y z name k=v .. ; x y z name .." (TestMain block syntax; box inclusive).
   Output per world (same text as xcheck.py's Python mirror):
     C x,y,z <signalAt x6> <hasNeighborSignal> <pistonSignal x6> <isPushable bits 72>
     R x,y,z dirIdx ext ok toPush.. / toDestroy..     (every cell holding a piston, 6 dirs x 2)
     X x,y,z <events of checkIfExtend at that piston>
   First line printed: ORDER <updateOrder> <shapeOrder>. -/
def dirOf : String → Option Dir
  | "down" => some .down | "up" => some .up | "north" => some .north
  | "south" => some .south | "west" => some .west | "east" => some .east | _ => none
def dStr : Dir → String
  | .down => "down" | .up => "up" | .north => "north" | .south => "south" | .west => "west" | .east => "east"
def parseBS (name : String) (kv : List (String × String)) : Except String BS := do
  let g (k : String) : Except String String :=
    match kv.find? (·.1 == k) with | some p => pure p.2 | none => throw s!"missing {k} for {name}"
  let b (k : String) : Except String Bool := do pure ((← g k) == "1")
  let d : Except String Dir := do
    match dirOf (← g "facing") with | some d => pure d | none => throw s!"bad facing"
  let instr (s : String) : Instr := match s with | "harp" => .harp | "basedrum" => .basedrum | "hat" => .hat | "bass" => .bass | _ => .harp
  match name with
  | "air" => pure .air | "sandstone" => pure .sandstone | "glass" => pure .glass
  | "redstone_block" => pure .redstoneBlock | "slime_block" => pure .slime | "honey_block" => pure .honey
  | "cyan_glazed_terracotta" => pure (.terracotta (← d))
  | "observer" => pure (.observer (← d) (← b "powered"))
  | "note_block" => pure (.noteBlock (instr (← g "instrument")) (← g "note").toNat! (← b "powered"))
  | "redstone_lamp" => pure (.lamp (← b "lit"))
  | "piston" => pure (.piston (← b "sticky") (← d) (← b "extended"))
  | "piston_head" => pure (.head (← b "sticky") (← d) (← b "short"))
  | _ => throw s!"unsupported block {name}"
def parseEntry (l : String) : Option (Pos × BS) :=
  match (l.splitOn " ").filter (· != "") with
  | x :: y :: z :: n :: ps =>
    let kv := ps.filterMap fun p => match p.splitOn "=" with | [k, v] => some (k, v) | _ => none
    match x.toInt?, y.toInt?, z.toInt?, parseBS n kv with
    | some x, some y, some z, .ok b => some (⟨x, y, z⟩, b)
    | _, _, _, _ => none
  | _ => none
def bit (b : Bool) : String := if b then "1" else "0"
def pStr (p : Pos) : String := s!"{p.x},{p.y},{p.z}"
def btName : BType → String
  | .piston => "piston" | .stickyPiston => "stickyPiston" | _ => "other"
def run (line : String) : IO Unit := do
  match line.splitOn "|" with
  | [hd, body] =>
    let bx := (hd.splitOn " ").filterMap (·.toInt?)
    let [x0, y0, z0, x1, y1, z1] := bx | IO.println "BADBOX"; return
    let ents := (body.splitOn ";").filterMap fun e => if e.trimAscii.toString == "" then none else parseEntry e.trimAscii.toString
    let s : St := St.ofList ents
    for x in List.range ((x1 - x0).toNat + 1) do
     for y in List.range ((y1 - y0).toNat + 1) do
      for z in List.range ((z1 - z0).toNat + 1) do
        let p : Pos := ⟨x0 + x, y0 + y, z0 + z⟩
        let st := s.get p
        let sigs := " ".intercalate (Dir.values.map fun d => toString (s.signalAt p d))
        let ps := "".intercalate (Dir.values.map fun f => bit (s.pistonSignal p f))
        let push := "".intercalate (Dir.values.flatMap fun d => [false, true].flatMap fun al => Dir.values.map fun c => bit (s.isPushable st p d al c))
        IO.println s!"C {pStr p} {sigs} {bit (s.hasNeighborSignal p)} {ps} {push}"
        match st with
        | .piston _ _ _ =>
          for d in Dir.values do
            for e in [false, true] do
              match resolve s p d e with
              | none => IO.println s!"R {pStr p} {d.data3d} {bit e} FUEL"
              | some (ok, r) =>
                IO.println s!"R {pStr p} {d.data3d} {bit e} {bit ok} {" ".intercalate (r.toPush.map pStr)} / {" ".intercalate (r.toDestroy.map pStr)}"
          let s' := ((checkIfExtend 1000 p st).run s).2
          let evs := s'.events.map fun (e : BEvent) => s!"{pStr e.pos}:{btName e.type}:{e.b0}:{e.b1}"
          IO.println s!"X {pStr p} {" ".intercalate evs}"
        | _ => pure ()
  | _ => IO.println "BADLINE"
def main : IO Unit := do
  IO.println s!"ORDER {" ".intercalate (updateOrder.map dStr)} {" ".intercalate (shapeOrder.map dStr)}"
  let stdin ← IO.getStdin
  let mut line ← stdin.getLine
  while line != "" do
    if line.trimAscii.toString != "" then
      IO.println "WORLD"
      run line.trimAscii.toString
    line ← stdin.getLine
