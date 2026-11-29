/- umcheck: numeric falsification of the Speed specs (Inv, P1, P2, P3) on a test case.
   usage: umcheck start.txt trigger.txt ticks   (same files as umtest). -/
import UM.Speed.Spec
import Std.Data.HashMap
import Std.Data.HashSet
open UM UM.Speed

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

instance : Hashable Pos := ⟨fun p => mixHash (hash p.x) (mixHash (hash p.y) (hash p.z))⟩

/-! ## Flattening (pure efficiency): world / beMap as HashMaps over all cells ever written -/

structure Cache where
  cands : Std.HashSet Pos := {}
  logLen : Nat := 0

def Cache.update (c : Cache) (s : St) : Cache := Id.run do
  let n := s.log.length
  let mut cands := c.cands
  for e in s.log.take (n - c.logLen) do
    match e with
    | .write p _ _ _ => cands := cands.insert p
    | _ => pure ()
  pure { cands, logLen := n }

def flatten (c : Cache) (s : St) : Cache × St :=
  let c := c.update s
  let (wm, bm) := c.cands.fold (fun (a : Std.HashMap Pos BS × Std.HashMap Pos (Option Nat)) p =>
    (a.1.insert p (s.world p), a.2.insert p (s.beMap p))) ({}, {})
  (c, { s with world := fun p => wm.getD p .air, beMap := fun p => bm.getD p none })

/-! ## Decidable Inv -/

def invCheck (c : Cache) (s : St) : List String := Id.run do
  let mut r : List String := []
  if !(s.upStack.isEmpty && s.upAdded.isEmpty && s.upCount == 0) then r := r ++ ["upIdle"]
  if s.tickingBE then r := r ++ ["tickingBE"]
  if !s.pendingT.isEmpty then r := r ++ ["pendingT"]
  for p in c.cands.toList do
    match s.beMap p with
    | none => pure ()
    | some id =>
      if !(id < s.bes.size) then r := r ++ [s!"mapSize {repr p}"]
      else
        let b := s.bes[id]!
        if !b.removed then
          if b.pos != p then r := r ++ [s!"mapLive pos {repr p}"]
          if !(s.world p).isMoving then r := r ++ [s!"mapLive notMoving {repr p}"]
          if b.progress > 2 then r := r ++ [s!"mapLive progress {repr p}"]
          if b.progress < b.progressO then r := r ++ [s!"mapLive progressO {repr p}"]
  for id in List.range s.bes.size do
    let b := s.bes[id]!
    if !b.removed && b.hasLevel && s.beMap b.pos != some id then r := r ++ [s!"liveMapped {id} {repr b.pos}"]
  let mut seenW : Std.HashSet Nat := {}
  let mut seenId : Std.HashSet Nat := {}
  for w in s.tickers do
    if seenW.contains w then r := r ++ ["tickers dup"]
    seenW := seenW.insert w
    match s.wr[w]! with
    | some id =>
      if s.bes[id]!.removed == false then
        if seenId.contains id then r := r ++ [s!"tickOnce be {id}"]
        seenId := seenId.insert id
    | none => pure ()
  pure r

/-! ## Accounting checks -/

def us : List Vec := Id.run do
  let mut l := []
  for x in [(-1 : Int), 0, 1] do
    for y in [(-1 : Int), 0, 1] do
      for z in [(-1 : Int), 0, 1] do
        l := l ++ [(⟨x, y, z⟩ : Vec)]
  pure l

/-- Acct S P K a b on cover L, as a list of failure descriptions. -/
def acctCheck (S P K : Nat) (L : List Pos) (a b : View) : List String := Id.run do
  let mut r := []
  let ca := cnt L a; let cb := cnt L b
  if cb > ca then r := r ++ [s!"cnt rose {ca}->{cb}"]
  if cb == ca then
    for u in us do
      let pa := phi L u a; let pb := phi L u b
      if pb > pa + S then r := r ++ [s!"phi u=({u.x},{u.y},{u.z}) {pa}->{pb} (allowed +{S})"]
    let oa := pot L a; let ob := pot L b
    if !(3 * (S + P) + oa ≤ ob + K * ca) then
      r := r ++ [s!"pot: 3*({S}+{P})+{oa} > {ob}+{K}*{ca}"]
  pure r

def logSince (s : St) (l0 : Nat) : List Change := (s.log.take (s.log.length - l0)).reverse

def nonAirCells (c : Cache) (s : St) : List Pos := c.cands.toList.filter (fun p => s.world p != .air)

def coverL (c : Cache) (a b : St) (l0 : Nat) : List Pos := Id.run do
  let mut set : Std.HashSet Pos := {}
  for p in nonAirCells c a do set := set.insert p
  for e in logSince b l0 do
    match e with
    | .write p _ _ _ => set := set.insert p
    | _ => pure ()
  pure set.toList

/-- (S, P): pushMoving writes, and maximal runs of consecutive pushMoving writes (one per non-empty moveBlocks). -/
def countSP (b : St) (l0 : Nat) : Nat × Nat := Id.run do
  let mut S := 0; let mut P := 0; let mut inRun := false
  for e in logSince b l0 do
    match e with
    | .write _ _ _ .pushMoving => S := S + 1; if !inRun then P := P + 1; inRun := true
    | .write .. => inRun := false
    | _ => pure ()
  pure (S, P)

structure Res where
  label : String
  ticks : Nat := 0
  zeroTickTicks : List Nat := []
  viol : Array String := #[]
  maxS : Nat := 0
  maxP : Nat := 0
  sumS : Nat := 0
  sumP : Nat := 0
  pMismatch : Nat := 0   -- ticks where P != ceil(S/12) (informational)
  moved : Nat := 0       -- ticks in which something moved (S>0)
  zviol : Array String := #[]   -- would-be violations on 0-tick ticks (informational)
  oos : Option String := none

def runCheck (label : String) (init trig : List (Pos × BS)) (fires bumps : List Pos) (m : Nat) : Res := Id.run do
  let n := 100000
  let mut s := (do for (p, b) in trig do poke 100000 p b
                   for p in fires do scheduleTick p .observer 2
                   for p in bumps do bump 100000 p : M Unit).run (St.ofList init) |>.2
  let mut cache : Cache := { cands := (init ++ trig).foldl (fun c e => c.insert e.1) {} }
  let mut res : Res := { label }
  (cache, s) := flatten cache s
  for t in List.range m do
    if s.oos.isSome then res := { res with oos := s.oos }; break
    let z0 := zeroTicks s
    let mut viol : Array String := #[]
    let v0 := invCheck cache s
    if !v0.isEmpty then viol := viol.push s!"Inv(pre) {v0}"
    let s0 := s
    -- pre
    let s1 := pre s
    let l1 := s1.log.length
    -- ph1
    let (c1, s2) := flatten cache (ph1 n s1)
    let L1 := coverL cache s1 s2 l1
    let v := invCheck c1 s2
    if !v.isEmpty then viol := viol.push s!"Inv(ph1) {v}"
    viol := viol ++ (acctCheck 0 0 0 L1 s1.view s2.view).toArray.map ("P1: " ++ ·)
    -- ph2
    let l2 := s2.log.length
    let (c2, s3) := flatten c1 (ph2 n s2)
    let L2 := coverL c1 s2 s3 l2
    let v := invCheck c2 s3
    if !v.isEmpty then viol := viol.push s!"Inv(ph2) {v}"
    let (S, P) := countSP s3 l2
    if S > 12 * P then viol := viol.push s!"P2: S={S} > 12*P={P}"
    viol := viol ++ (acctCheck S P 0 L2 s2.view s3.view).toArray.map ("P2: " ++ ·)
    if P != (S + 11) / 12 then res := { res with pMismatch := res.pMismatch + 1 }
    -- mid, ph3
    let s4 := mid s3
    let l4 := s4.log.length
    let (c3, s5) := flatten c2 (ph3 n s4)
    let L3 := coverL c2 s4 s5 l4
    let v := invCheck c3 s5
    if !v.isEmpty then viol := viol.push s!"Inv(ph3) {v}"
    viol := viol ++ (acctCheck 0 0 1 L3 s4.view s5.view).toArray.map ("P3: " ++ ·)
    let zt := zeroTicks s5 - z0
    cache := c3; s := s5
    res := { res with ticks := res.ticks + 1, maxS := max res.maxS S, maxP := max res.maxP P,
                      sumS := res.sumS + S, sumP := res.sumP + P, moved := res.moved + (if S > 0 then 1 else 0) }
    if zt > 0 then res := { res with zeroTickTicks := res.zeroTickTicks ++ [t + 1], zviol := res.zviol ++ viol.map (s!"tick {t+1}: " ++ ·) }
    else res := { res with viol := res.viol ++ viol.map (s!"tick {t+1}: " ++ ·) }
    if s.oos.isSome then res := { res with oos := s.oos }; break
  pure res

def printRes (r : Res) : IO Unit := do
  IO.println s!"RUN {r.label}: ticks={r.ticks} moved-ticks={r.moved} sumS={r.sumS} sumP={r.sumP} maxS={r.maxS} maxP={r.maxP} P!=ceil(S/12) in {r.pMismatch} ticks, 0-tick ticks={r.zeroTickTicks}, oos={r.oos}, violations={r.viol.size}, zero-tick-tick violations={r.zviol.size}"
  for v in r.zviol.toList.take 6 do IO.println s!"  0TICK-VIOLATION {v}"
  for v in r.viol.toList.take 12 do IO.println s!"  VIOLATION {v}"

def main (args : List String) : IO UInt32 := do
  let sf :: tf :: ms :: _ := args | IO.eprintln "usage: umcheck start trig ticks"; return 2
  let start := nonAir (← readWorld sf)
  let mut trig : List (Pos × BS) := []
  let mut fires : List Pos := []
  let mut bumps : List Pos := []
  let mut auto := true
  for l in (← IO.FS.lines tf) do
    let l := l.trimAscii.toString
    if l.isEmpty || l.startsWith "#" then continue
    if let some r := l.dropPrefix? "poke " then
      match parseLine r.toString with
      | .ok v => trig := trig ++ [v]
      | .error e => IO.eprintln s!"ERROR {e}"; return 2
    else if l == "noauto" then auto := false
    else if let some (r, upd) := (l.dropPrefix? "fire ").map (·, false) <|> (l.dropPrefix? "update ").map (·, true) then
      match (r.toString.splitOn " ").filterMap (·.toInt?) with
      | [x, y, z] => if upd then bumps := bumps ++ [⟨x, y, z⟩] else fires := fires ++ [⟨x, y, z⟩]
      | _ => IO.eprintln s!"ERROR bad trigger {l}"; return 2
    else IO.eprintln s!"ERROR bad trigger {l}"; return 2
  let m := ms.toNat!
  let obs := if auto then (start.filter (·.2.btype == .observer)).map (·.1) else []
  let mut tasks : List (Task Res) := []
  if !trig.isEmpty || !fires.isEmpty || !bumps.isEmpty || obs.isEmpty then
    tasks := [Task.spawn fun _ => runCheck "manual" start trig fires bumps m]
  for p in obs do
    tasks := tasks ++ [Task.spawn fun _ => runCheck s!"observer {p.x} {p.y} {p.z}" start [] [p] [] m]
  let mut bad := 0
  for t in tasks do
    let r := t.get
    printRes r
    bad := bad + r.viol.size
  IO.println s!"TOTAL violations={bad}"
  return 0
