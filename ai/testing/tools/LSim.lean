import UM.Tick
open UM
/- LSim: reads configs from stdin, one per line:
   "<src> | x y z f [s] | ..."  src = RS | OBS:<facing>:<cond 0/1>:<trig g|p>
   pistons: facing letter D U N S W E; optional trailing 's' = sticky.
   Prints max number of simultaneously extended piston bases over ticks 0..8 and the per-tick counts. -/
def dirOf : String → Dir
  | "D" => .down | "U" => .up | "N" => .north | "S" => .south | "W" => .west | _ => .east
def Pstr (s : String) : Pos :=
  match (s.splitOn ",").map String.toInt! with | [x,y,z] => ⟨x,y,z⟩ | _ => ⟨0,0,0⟩
def cnt (s : St) : Nat := Id.run do
  let mut c := 0
  for x in [0:11] do for y in [0:11] do for z in [0:11] do
    match s.get ⟨(x:Int)-5,(y:Int)-5,(z:Int)-5⟩ with
    | .piston _ _ true => c := c + 1
    | _ => pure ()
  return c
def runLine (line : String) : String := Id.run do
  let parts := (line.splitOn "|").map (fun (x:String) => x.trimAscii.toString)
  let src := parts.headD "RS"
  let pis := (parts.drop 1).filter (· != "") |>.map fun t =>
    match t.splitOn " " with
    | [p, f] => (Pstr p, BS.piston false (dirOf f) false)
    | [p, f, _] => (Pstr p, BS.piston true (dirOf f) false)
    | _ => (⟨0,0,0⟩, BS.air)
  let o : Pos := ⟨0,0,0⟩
  let mut s : St := St.ofList pis
  if src == "RS" then
    s := (poke 100000 o .redstoneBlock |>.run s).2
  else
    match src.splitOn ":" with
    | [_, f, c, t] =>
      let d := dirOf f
      let fr := o.rel d
      let pre := if t == "p" then pis.filter (·.1 != fr) else pis
      let mut l := pre ++ [(o, BS.observer d false)]
      if c == "1" then l := l ++ [(o.rel d.opp, BS.sandstone)]
      s := St.ofList l
      s := (poke 100000 (o.rel d) (if t == "g" then BS.glass else ((pis.find? (·.1 == fr)).map (·.2) |>.getD BS.glass)) |>.run s).2
    | _ => pure ()
  let mut best := cnt s
  let mut tr := [best]
  for _ in [0:6] do
    s := (runTicks 100000 1 |>.run s).2
    let c := cnt s
    tr := tr ++ [c]
    if c > best then best := c
  return s!"{best} {tr} {match s.oos with | some r => "OOS:"++r | none => ""}"
def main : IO Unit := do
  let stdin ← IO.getStdin
  let mut line ← stdin.getLine
  while line != "" do
    if line.trimAscii.toString != "" then IO.println (runLine line.trimAscii.toString)
    line ← stdin.getLine
