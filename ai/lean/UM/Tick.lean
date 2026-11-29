/-
  UM.Tick : one server game tick, ServerLevel.tick [ServerLevel:363-478] restricted by ASSUMPTIONS C1-C5:
  handlingTick=true -> tickTime (gameTime+1) -> block ticks -> (fluids: none; raids, chunk ticking: inert)
  -> block events -> handlingTick=false -> (entities: none) -> block entities.
-/
import UM.Engine

namespace UM

/-- LevelTicks.tick [LevelTicks:81-91]: collect all due ticks first (removing them from the dedupe set),
    run them in (priority, subTickOrder) order (P1); detect backlog / mixed trigger times (D3). -/
def blockTicksPhase (n : Nat) : M Unit := do
  let s ← get
  let gt := s.gameTime
  let due := s.ticks.filter (fun t => decide (t.trigger ≤ gt))
  if due.any (fun t => t.trigger != gt) then setOos "due block ticks with different trigger times"
  let order := sortByKey (fun (t : STick) => ((t.prio + 1000).toNat, t.sub)) due
  modify fun s => { s with ticks := s.ticks.filter (fun t => decide (t.trigger > gt)) }
  for t in order do
    blockTick n t.pos t.type

/-- runBlockEvents [ServerLevel:1270-1295] + doBlockEvent [ServerLevel:1297-1300]; all chunks ticking (C4). -/
def runBlockEvents (n : Nat) : M Unit :=
  match n with
  | 0 => setOos "fuel"
  | k+1 => do
    match (← get).events with
    | [] => pure ()
    | e :: rest =>
      modify fun s => { s with events := rest }
      let st ← getS e.pos
      if st.btype == e.type then discard <| triggerEvent k st e.pos e.b0 e.b1
      runBlockEvents k

/-- BoundTickingBlockEntity.tick [LevelChunk:757-787]. -/
def boundTick (n id : Nat) : M Unit := do
  let s ← get
  let be := s.bes[id]!
  if !be.removed && be.hasLevel then       -- isTicking [LevelChunk:414-421] (C4)
    match s.get be.pos with
    | .moving .. => beTick n id                                -- BlockEntityType.isValid
    | _ => pure ()

/-- Level.tickBlockEntities [Level:527-547]. -/
def tickBlockEntities (n : Nat) : M Unit := do
  modify fun s => { s with tickingBE := true, tickers := s.tickers ++ s.pendingT, pendingT := [] }
  let list := (← get).tickers
  let mut kept : List Nat := []
  for w in list do
    let s ← get
    match s.wr[w]! with
    | none => pure ()                                           -- NULL_TICKER: removed
    | some id =>
      if s.bes[id]!.removed then pure ()
      else
        boundTick n id
        kept := kept ++ [w]
  modify fun s => { s with tickers := kept, tickingBE := false }

/-- One game tick. -/
def serverTick (n : Nat) : M Unit := do
  modify fun s => { s with handling := true, gameTime := s.gameTime + 1 }   -- [365, 392, 485-489]
  blockTicksPhase n                                                           -- [396-403]
  runBlockEvents n                                                         -- [413-415]
  modify fun s => { s with handling := false }                               -- [417]
  tickBlockEntities n                                                        -- [460]

def runTicks (n : Nat) : Nat → M Unit
  | 0 => pure ()
  | k+1 => do serverTick n; runTicks n k

/-- A world from a finite list of blocks (everything else air), no pending ticks/events/BEs. -/
def St.ofList (l : List (Pos × BS)) (gameTime : Int := 0) : St :=
  { world := fun p => (l.find? (·.1 == p)).map (·.2) |>.getD .air, gameTime }

/-- An external trigger: setBlock outside any tick phase with flags 3 (like a player placing a block,
    but without placement logic). Used to start machines in examples. -/
def poke (n : Nat) (p : Pos) (st : BS) : M Unit := discard <| setBlock n .removeBlock p st 3 512

/-- An external trigger: one neighbour update delivered to the block at `p` (NeighborUpdater.neighborChanged
    with an air source), outside any tick phase, as if a block next to it had changed. -/
def bump (n : Nat) (p : Pos) : M Unit := addAndRun n (.simple p .air)

end UM
