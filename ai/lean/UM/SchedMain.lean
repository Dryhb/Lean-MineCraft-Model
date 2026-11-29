/- umsched: scheduled-trigger driver for research searches (power(x,t) schedules).
   usage: umsched start.txt sched.txt ticks
   sched.txt lines: `t x y z name k=v ...` = setBlock (flags 3, like a player) at the START of tick t (t = 1..ticks);
   name `air` removes.  `t ev x y z b0` = queue a piston block event (b0 0 = extend, 1 = retract) at the start of tick t.
   Output: one JSON line per tick: {"t":..,"oos":..,"zt":<0-tick placements so far>,"blocks":[[x,y,z,state],..],"be":[[x,y,z,moved,dir,ext,src],..]}
   (be = moving block entities created during that tick). Copies the parsers of TestMain (not edited). -/
import UM.Tick
import UM.Flying
import Lean.Data.Json
open UM
def dirOf : String → Option Dir
  | "down" => some .down | "up" => some .up | "north" => some .north
  | "south" => some .south | "west" => some .west | "east" => some .east | _ => none

def bases := ["harp","basedrum","snare","hat","bass","flute","bell","guitar","chime","xylophone",
  "iron_xylophone","cow_bell","didgeridoo","bit","banjo","pling"]

def heads := ["zombie","skeleton","creeper","dragon","wither_skeleton","piglin","custom_head"]

def idx (l : List String) (s : String) : Option Nat := (l.zipIdx.find? (·.1 == s)).map (·.2)

def instrOf : String → Option Instr
  | "harp" => some .harp | "basedrum" => some .basedrum | "hat" => some .hat | "bass" => some .bass
  | s => (idx bases s).map .otherBase <|> (idx heads s).map .mobHead

def parseBS (name : String) (kv : List (String × String)) : Except String BS := do
  let g (k : String) : Except String String :=
    match kv.find? (·.1 == k) with | some p => pure p.2 | none => throw s!"missing {k} for {name}"
  let b (k : String) : Except String Bool := do pure ((← g k) == "1")
  let d : Except String Dir := do
    match dirOf (← g "facing") with | some d => pure d | none => throw s!"bad facing"
  match name with
  | "air" => pure .air | "sandstone" => pure .sandstone | "glass" => pure .glass
  | "redstone_block" => pure .redstoneBlock | "slime_block" => pure .slime | "honey_block" => pure .honey
  | "cyan_glazed_terracotta" => pure (.terracotta (← d))
  | "observer" => pure (.observer (← d) (← b "powered"))
  | "note_block" =>
    match instrOf (← g "instrument") with
    | some i => pure (.noteBlock i (← g "note").toNat! (← b "powered"))
    | none => throw "bad instrument"
  | "redstone_lamp" => pure (.lamp (← b "lit"))
  | "piston" => pure (.piston (← b "sticky") (← d) (← b "extended"))
  | "piston_head" => pure (.head (← b "sticky") (← d) (← b "short"))
  | "iron_trapdoor" => pure (.trapdoor (← d) ((← g "half") == "top") (← b "open") (← b "powered"))
  | _ => throw s!"unsupported block {name}"

def parseLine (l : String) : Except String (Pos × BS) := do
  match (l.splitOn " ").filter (· != "") with
  | x :: y :: z :: n :: ps =>
    let kv := ps.filterMap fun p => match p.splitOn "=" with | [k, v] => some (k, v) | _ => none
    let i (s : String) : Except String Int := match s.toInt? with | some v => pure v | none => throw s!"bad int {s}"
    pure (⟨← i x, ← i y, ← i z⟩, ← parseBS n kv)
  | _ => throw s!"bad line: {l}"

def dStr : Dir → String
  | .down => "down" | .up => "up" | .north => "north" | .south => "south" | .west => "west" | .east => "east"

def bS (b : Bool) : String := if b then "true" else "false"

def iStr : Instr → String
  | .harp => "harp" | .basedrum => "basedrum" | .hat => "hat" | .bass => "bass"
  | .otherBase k => bases.getD k "harp" | .mobHead k => heads.getD k "zombie"

def bsStr : BS → String
  | .air => "air" | .sandstone => "sandstone" | .glass => "glass" | .redstoneBlock => "redstone_block"
  | .slime => "slime_block" | .honey => "honey_block"
  | .terracotta f => s!"cyan_glazed_terracotta[facing={dStr f}]"
  | .observer f p => s!"observer[facing={dStr f},powered={bS p}]"
  | .noteBlock i n p => s!"note_block[instrument={iStr i},note={n},powered={bS p}]"
  | .lamp l => s!"redstone_lamp[lit={bS l}]"
  | .piston s f e => s!"{if s then "sticky_piston" else "piston"}[extended={bS e},facing={dStr f}]"
  | .head s f sh => s!"piston_head[facing={dStr f},short={bS sh},type={if s then "sticky" else "normal"}]"
  | .moving s f => s!"moving_piston[facing={dStr f},type={if s then "sticky" else "normal"}]"
  | .trapdoor f t o p => s!"iron_trapdoor[facing={dStr f},half={if t then "top" else "bottom"},open={bS o},powered={bS p}]"

def jsS (s : String) : String := (Lean.Json.str s).compress

def bbox (l : List Pos) : Pos × Pos :=
  match l with
  | [] => (⟨0,0,0⟩, ⟨0,0,0⟩)
  | p :: _ => l.foldl (fun (a, b) q => (⟨min a.x q.x, min a.y q.y, min a.z q.z⟩, ⟨max b.x q.x, max b.y q.y, max b.z q.z⟩)) (p, p)

def scan (s : St) (lo hi : Pos) : List (Pos × BS) := Id.run do
  let mut out := []
  for x in List.range (hi.x - lo.x + 1).toNat do
    for y in List.range (hi.y - lo.y + 1).toNat do
      for z in List.range (hi.z - lo.z + 1).toNat do
        let p : Pos := ⟨lo.x + x, lo.y + y, lo.z + z⟩
        let b := s.world p
        if !b.isAir then out := (p, b) :: out
  return out.reverse

def main (args : List String) : IO UInt32 := do
  let sf :: scf :: ms :: _ := args | IO.eprintln "usage: umsched start.txt sched.txt ticks"; return 2
  let mut init : List (Pos × BS) := []
  for l in (← IO.FS.lines sf) do
    if l.trimAscii.toString.isEmpty then continue
    match parseLine l.trimAscii.toString with
    | .ok e => init := init ++ [e]
    | .error m => IO.eprintln m; return 1
  let mut sch : List (Nat × String) := []
  for l in (← IO.FS.lines scf) do
    let w := l.trimAscii.toString.splitOn " " |>.filter (· ≠ "")
    match w with
    | t :: rest => if !rest.isEmpty then sch := sch ++ [((t : String).toNat!, " ".intercalate rest)]
    | [] => pure ()
  let T := ms.toNat!
  let mut s := St.ofList init
  let pts := init.map (·.1)
  let (lo0, hi0) := bbox pts
  let mut lo : Pos := ⟨lo0.x - 20, lo0.y - 6, lo0.z - 6⟩
  let mut hi : Pos := ⟨hi0.x + 20, hi0.y + 6, hi0.z + 6⟩
  for t in List.range T do
    let tk := t + 1
    for (tt, cmd) in sch do
      if tt == tk then
        let w := cmd.splitOn " " |>.filter (· ≠ "")
        match w with
        | "ev" :: x :: y :: z :: b0 :: _ =>
          let p : Pos := ⟨x.toInt!, y.toInt!, z.toInt!⟩
          let st := s.get p
          s := ((blockEvent ⟨p, st.btype, b0.toNat!, st.facing.data3d⟩).run s).2
        | _ =>
          match parseLine cmd with
          | .ok (p, b) => s := ((poke 100000 p b).run s).2
          | .error m => IO.eprintln m
    let nb := s.bes.size
    s := ((serverTick 100000).run s).2
    let blocks := scan s lo hi
    let bes := (List.range (s.bes.size - nb)).map (fun i => s.bes[nb + i]!)
    let beJs := bes.map (fun b => s!"[{b.pos.x},{b.pos.y},{b.pos.z},{jsS (bsStr b.moved)},{jsS (dStr b.dir)},{b.extending},{b.source}]")
    let oos := match s.oos with | some r => jsS r | none => "null"
    IO.println (s!"\{\"t\":{tk},\"oos\":{oos},\"zt\":{zeroTicks s},\"blocks\":[" ++
      ",".intercalate (blocks.map fun (p, b) => s!"[{p.x},{p.y},{p.z},{jsS (bsStr b)}]") ++ "],\"be\":[" ++ ",".intercalate beJs ++ "]}")
  return 0
