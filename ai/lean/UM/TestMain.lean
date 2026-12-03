/- umtest: start.txt trig.txt end.txt maxTicks. trig.txt lines: `poke x y z name k=v`, `fire x y z` (observer),
   `update x y z` (neighbour update to that block), `noauto` (skip the automatic per-observer runs). Line format: `x y z name k=v ...` (see testing/tools/decode.py). -/
import UM.Tick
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

/-- parse block name + props -/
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

def readWorld (f : String) (pre : String := "") : IO (List (Pos × BS)) := do
  let mut r := []
  for l in (← IO.FS.lines f) do
    let l := l.trimAscii.toString
    if l.isEmpty || l.startsWith "#" then continue
    let l := if pre != "" then (l.dropPrefix? pre).map (·.toString) |>.getD l else l
    match parseLine l with
    | .ok v => r := r ++ [v]
    | .error e => IO.eprintln s!"ERROR {e}"; IO.Process.exit 2
  pure r

def nonAir (l : List (Pos × BS)) : List (Pos × BS) := l.filter (!·.2.isAir)

def normalize (l : List (Pos × BS)) : List (Pos × BS) :=
  match l with
  | [] => []
  | _ =>
    let mx := l.foldl (fun a p => min a p.1.x) l.head!.1.x
    let my := l.foldl (fun a p => min a p.1.y) l.head!.1.y
    let mz := l.foldl (fun a p => min a p.1.z) l.head!.1.z
    l.map fun (p, s) => (⟨p.x - mx, p.y - my, p.z - mz⟩, s)

def fmt (e : Pos × BS) : String := s!"{e.1.x} {e.1.y} {e.1.z} {repr e.2}"

def diff (a b : List (Pos × BS)) : List String :=
  (a.filter (!b.contains ·)).map (fun e => "- world  " ++ fmt e) ++ (b.filter (!a.contains ·)).map (fun e => "+ target " ++ fmt e)

def dStr : Dir → String
  | .down => "down" | .up => "up" | .north => "north" | .south => "south" | .west => "west" | .east => "east"
def bS (b : Bool) : String := if b then "true" else "false"
def iStr : Instr → String
  | .harp => "harp" | .basedrum => "basedrum" | .hat => "hat" | .bass => "bass"
  | .otherBase k => bases.getD k "harp" | .mobHead k => heads.getD k "zombie"

/-- Minecraft block-state string, e.g. `observer[facing=east,powered=false]`. -/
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

def js (s : String) : String := (Lean.Json.str s).compress
def jsOpt : Option String → String | some s => js s | none => "null"

/-- scan box = bbox of the given blocks + 16 margin (follows the machine). -/
def boxOf (l : List (Pos × BS)) : Pos × Pos :=
  match l with
  | [] => (⟨-16, -16, -16⟩, ⟨16, 16, 16⟩)
  | h :: _ =>
    let f (g : Int → Int → Int) (c : Pos → Int) := l.foldl (fun a p => g a (c p.1)) (c h.1)
    (⟨f min (·.x) - 16, f min (·.y) - 16, f min (·.z) - 16⟩, ⟨f max (·.x) + 16, f max (·.y) + 16, f max (·.z) + 16⟩)

/-- Reference full scan (kept as the specification of `scanBox`). -/
def scanBoxSlow (s : St) (b : Pos × Pos) : List (Pos × BS) := Id.run do
  let mut r := []
  for i in List.range ((b.2.x - b.1.x).toNat + 1) do
    for j in List.range ((b.2.y - b.1.y).toNat + 1) do
      for k in List.range ((b.2.z - b.1.z).toNat + 1) do
        let p : Pos := ⟨b.1.x + (i : Int), b.1.y + (j : Int), b.1.z + (k : Int)⟩
        let v := s.get p
        if !v.isAir then r := (p, v) :: r
  pure r

instance : Hashable Pos := ⟨fun p => mixHash (hash p.x) (mixHash (hash p.y) (hash p.z))⟩

/-- Driver-side cache: the set of cells that can differ from air (initial blocks + every written cell),
    and a flattened world (HashMap) agreeing with `St.world` everywhere. Pure efficiency. -/
structure Cache where
  cands : Std.HashSet Pos := {}
  logLen : Nat := 0

/-- Add the cells written since the last call (the ghost log is newest-first; every world write logs). -/
def Cache.update (c : Cache) (s : St) : Cache := Id.run do
  let n := s.log.length
  let mut cands := c.cands
  for e in s.log.take (n - c.logLen) do
    match e with
    | .write p _ _ _ => cands := cands.insert p
    | _ => pure ()
  pure { cands, logLen := n }

/-- Same result as `scanBoxSlow s b` (descending lexicographic order of cells in the box), but reads only
    candidate cells, and flattens `s.world` into a HashMap lookup so later `get`s are O(1). -/
def scanBox (c : Cache) (s : St) (b : Pos × Pos) : Cache × St × List (Pos × BS) :=
  let c := c.update s
  let vals := c.cands.fold (fun (a : Array (Pos × BS)) p => a.push (p, s.get p)) #[]
  let m : Std.HashMap Pos BS := vals.foldl (fun m (p, v) => m.insert p v) {}
  let inBox (p : Pos) := b.1.x ≤ p.x && p.x ≤ b.2.x && b.1.y ≤ p.y && p.y ≤ b.2.y && b.1.z ≤ p.z && p.z ≤ b.2.z
  let sel := vals.filter fun (p, v) => !v.isAir && inBox p
  let lt (a b : Pos × BS) : Bool :=
    a.1.x > b.1.x || (a.1.x == b.1.x && (a.1.y > b.1.y || (a.1.y == b.1.y && a.1.z > b.1.z)))
  (c, { s with world := fun p => m.getD p .air }, (sel.qsort lt).toList)

structure Run where
  label : String
  pos : Option Pos
  ok : List Nat := []
  best : Nat := 0
  score : Nat := 1000000000
  diff : List String := []
  oos : Option String := none
  trace : Array String := #[]

def tickJs (t : Nat) (oos : Option String) (w : List (Pos × BS)) (log : String := "[]") : String :=
  s!"\{\"t\":{t},\"oos\":{jsOpt oos},\"blocks\":[" ++ ",".intercalate (w.map fun (p, b) => s!"[{p.x},{p.y},{p.z},{js (bsStr b)}]") ++ "],\"log\":" ++ log ++ "}"

def btStr : BType → String
  | .air => "air" | .sandstone => "sandstone" | .glass => "glass" | .terracotta => "cyan_glazed_terracotta"
  | .redstoneBlock => "redstone_block" | .slime => "slime_block" | .honey => "honey_block" | .observer => "observer"
  | .noteBlock => "note_block" | .lamp => "redstone_lamp" | .piston => "piston" | .stickyPiston => "sticky_piston"
  | .head => "piston_head" | .moving => "moving_piston" | .trapdoor => "iron_trapdoor"

def siteStr (x : Site) : String := ((toString (repr x)).splitOn ".").getLast!

/-- One ghost-log entry as JSON: ["w",x,y,z,old,new,site] | ["s",x,y,z,type,trigger,prio,accepted] | ["e",x,y,z,type,b0,b1,accepted]
    | ["be",id,x,y,z,moved,dir,extending,source] (moving-block entity; `s` = any later state: BE fields read here never change). -/
def changeJs (s : St) : Change → String
  | .write p o n st => s!"[\"w\",{p.x},{p.y},{p.z},{js (bsStr o)},{js (bsStr n)},{js (siteStr st)}]"
  | .schedule t a => s!"[\"s\",{t.pos.x},{t.pos.y},{t.pos.z},{js (btStr t.type)},{t.trigger},{t.prio},{a}]"
  | .event e a => s!"[\"e\",{e.pos.x},{e.pos.y},{e.pos.z},{js (btStr e.type)},{e.b0},{e.b1},{a}]"
  | .newBE i => match s.bes[i]? with
    | some b => s!"[\"be\",{i},{b.pos.x},{b.pos.y},{b.pos.z},{js (bsStr b.moved)},{js (dStr b.dir)},{b.extending},{b.source}]"
    | none => s!"[\"be\",{i}]"

/-- Log entries i..j-1 in execution order (the log is newest-first), with `["phase",name]` markers at the given positions. -/
def logJs (s : St) (i : Nat) (marks : List (Nat × String)) : String := Id.run do
  let es := (s.log.take (s.log.length - i)).reverse
  let mut o : Array String := #[]
  let mut k := i
  for e in es do
    for (m, nm) in marks do if m == k then o := o.push s!"[\"phase\",{js nm}]"
    o := o.push (changeJs s e); k := k + 1
  for (m, nm) in marks do if m ≥ k then o := o.push s!"[\"phase\",{js nm}]"
  pure ("[" ++ ",".intercalate o.toList ++ "]")

/-- `serverTick` (Tick.lean) statement by statement, additionally returning the log length after each phase
    (reads only; the state transition is the same). -/
def serverTickPhased (n : Nat) : M (List (Nat × String)) := do
  let l0 := (← get).log.length
  modify fun s => { s with handling := true, gameTime := s.gameTime + 1 }
  blockTicksPhase n
  let l1 := (← get).log.length
  runBlockEvents n
  let l2 := (← get).log.length
  modify fun s => { s with handling := false }
  tickBlockEntities n
  pure [(l0, "block ticks"), (l1, "block events"), (l2, "block entities")]

/-- The phased tick has exactly the state transition of `serverTick` (the extra reads change nothing). -/
theorem serverTickPhased_run (n : Nat) (s : St) : ((serverTickPhased n).run s).2 = ((serverTick n).run s).2 := by
  simp [serverTickPhased, serverTick, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure]
  repeat' split
  all_goals simp_all

def simulate (label : String) (init trig : List (Pos × BS)) (fires bumps : List Pos) (fp : Option Pos)
    (target : List (Pos × BS)) (m : Nat) (pulse : List Pos := []) : Run := Id.run do
  let mut s := (do for (p, b) in trig do poke 100000 p b
                   for p in fires do scheduleTick p .observer 2
                   for p in bumps do bump 100000 p : M Unit).run (St.ofList init) |>.2
  let mut box := boxOf (init ++ trig)
  let mut cache : Cache := { cands := (init ++ trig).foldl (fun c e => c.insert e.1) {} }
  let (c0, s0, w0) := scanBox cache s box
  cache := c0; s := s0
  let mut r : Run := { label, pos := fp, trace := #[tickJs 0 s.oos w0 (logJs s 0 [(0, "trigger")])] }
  box := if w0.isEmpty then box else boxOf w0
  for t in List.range m do
    let (marks, s') := (serverTickPhased 100000).run s
    let tl := logJs s' marks.head!.1 marks
    s := s'
    if t == 0 then s := ((do for p in pulse do poke 100000 p .air : M Unit).run s).2   -- `pulse`: the poked block lasts 1 gt
    let (c1, s1, w) := scanBox cache s box
    cache := c1; s := s1
    box := if w.isEmpty then box else boxOf w
    let bad := s.oos.isSome || w.any (·.2.btype == .moving)
    let d := diff (normalize w) target
    if !bad && d.isEmpty then r := { r with ok := r.ok ++ [t+1] }
    let sc := d.length + (if bad then 1000000 else 0)
    if sc < r.score then r := { r with best := t+1, score := sc, diff := d, oos := s.oos }
    r := { r with trace := r.trace.push (tickJs (t+1) s.oos w tl) }
  pure r

def main (args : List String) : IO UInt32 := do
  let sf :: tf :: ef :: ms :: rest := args | IO.eprintln "usage: umtest start trig end maxticks [trace.json]"; return 2
  let start := nonAir (← readWorld sf)
  let target := normalize (nonAir (← readWorld ef))
  let mut trig : List (Pos × BS) := []
  let mut fires : List Pos := []
  let mut bumps : List Pos := []
  let mut auto := true
  let mut pulse : List Pos := []
  for l in (← IO.FS.lines tf) do
    let l := l.trimAscii.toString
    if l.isEmpty || l.startsWith "#" then continue
    if let some r := l.dropPrefix? "poke " then
      match parseLine r.toString with
      | .ok v => trig := trig ++ [v]
      | .error e => IO.eprintln s!"ERROR {e}"; return 2
    else if let some r := l.dropPrefix? "pulse " then   -- `pulse x y z`: redstone block placed before tick 1, removed after it
      match (r.toString.splitOn " ").filterMap (·.toInt?) with
      | [x, y, z] => trig := trig ++ [(⟨x, y, z⟩, .redstoneBlock)]; pulse := pulse ++ [⟨x, y, z⟩]
      | _ => IO.eprintln s!"ERROR bad trigger {l}"; return 2
    else if l == "noauto" then auto := false
    else if let some (r, upd) := (l.dropPrefix? "fire ").map (·, false) <|> (l.dropPrefix? "update ").map (·, true) then
      match (r.toString.splitOn " ").filterMap (·.toInt?) with
      | [x, y, z] => if upd then bumps := bumps ++ [⟨x, y, z⟩] else fires := fires ++ [⟨x, y, z⟩]
      | _ => IO.eprintln s!"ERROR bad trigger {l}"; return 2
    else IO.eprintln s!"ERROR bad trigger {l}"; return 2
  let m := ms.toNat!
  let obs := if auto then (start.filter (·.2.btype == .observer)).map (·.1) else []
  -- runs are independent pure computations: one Task each (parallel), results kept in the same order
  let t0 ← IO.monoNanosNow
  let mut tasks : List (Task Run) := []
  if !trig.isEmpty || !fires.isEmpty || !bumps.isEmpty || obs.isEmpty then
    tasks := [Task.spawn fun _ => simulate "manual" start trig fires bumps none target m pulse]
  for p in obs do
    tasks := tasks ++ [Task.spawn fun _ => simulate s!"observer {p.x} {p.y} {p.z}" start [] [p] [] (some p) target m]
  let runs := tasks.map Task.get
  -- force every run (its last tick) before reading the clock: SIMTIME = simulation only (no startup/parsing/output)
  let forced := runs.foldl (fun a r => a + r.trace.size + r.score) 0
  let t1 ← IO.monoNanosNow
  IO.println s!"SIMTIME {(t1 - t0) / 1000} us ({forced})"
  for r in runs do
    let ps := match r.pos with | some p => s!"[{p.x},{p.y},{p.z}]" | none => "null"
    IO.println s!"RUN \{\"label\":{js r.label},\"pos\":{ps},\"match_ticks\":{r.ok},\"best_tick\":{r.best},\"score\":{r.score},\"oos\":{jsOpt r.oos}}"
  let some ch := (runs.find? (!·.ok.isEmpty)).orElse (fun _ => runs.foldl (fun a r => match a with
      | some b => if r.score < b.score then some r else a | none => some r) none) | return 2
  if let [f] := rest then
    IO.FS.writeFile f (s!"\{\"run\":{js ch.label},\"match_ticks\":{ch.ok},\"ticks\":[\n" ++ ",\n".intercalate ch.trace.toList ++ "\n]}")
  if !ch.ok.isEmpty then IO.println s!"RESULT match_ticks={ch.ok}"
  else
    IO.println "RESULT nomatch"
    IO.println s!"closest run {ch.label} tick {ch.best}, diff {ch.diff.length}"
    for l in ch.diff do IO.println l
    if let some o := ch.oos then IO.println s!"oos {o}"
  return 0
