/-
  UM.State : the whole server state the model needs, plus pure readers (block lookup, signals, isPushable).
-/
import UM.Block

namespace UM

/-- PistonMovingBlockEntity [PistonMovingBlockEntity:38-65] + BlockEntity bookkeeping.
    progress/progressO in halves: 0, 1, 2 = 0.0, 0.5, 1.0 (ASSUMPTIONS S2). -/
structure BE where
  pos : Pos
  cached : BS          -- BlockEntity.blockState
  moved : BS
  dir : Dir
  extending : Bool
  source : Bool
  progress : Nat := 0
  progressO : Nat := 0
  lastTicked : Int := 0
  removed : Bool := false
  hasLevel : Bool := false
  deriving Repr, Inhabited

/-- ScheduledTick [ScheduledTick]; priority NORMAL = 0 [TickPriority]. -/
structure STick where
  pos : Pos
  type : BType
  trigger : Int
  prio : Int
  sub : Nat
  deriving Repr, DecidableEq

/-- BlockEventData (value equality) [BlockEventData]. -/
structure BEvent where
  pos : Pos
  type : BType
  b0 : Nat
  b1 : Nat
  deriving Repr, DecidableEq

/-- CollectingNeighborUpdater entries [CollectingNeighborUpdater:114-215] (FullNeighborUpdate unreachable, E5). -/
inductive Upd
  | simple (pos : Pos) (src : BType)
  /-- MultiNeighborUpdate: `rest` = directions still to update (UPDATE_ORDER minus the skipped one). -/
  | multi (src : Pos) (blk : BType) (rest : List Dir)
  | shape (dir : Dir) (nState : BS) (pos nPos : Pos) (flags : Nat) (limit : Int)
  deriving Repr, Inhabited

/-- Ghost tag: which Java call site wrote a cell (provenance; no semantic effect). -/
inductive Site
  | pistonRecheck | pistonExtended | pistonToMoving | armToAir | destroyPopped | pushMoving | headMoving
  | vacate | landing | landingAir | finalTick | finalTickPlace | removeBlock | destroyBlock | shapeChange
  | observerTick | observerReset | lampOn | lampOff | noteToggle | trapdoorToggle
  deriving Repr, DecidableEq

/-- Ghost log entry. -/
inductive Change
  | write (pos : Pos) (old new : BS) (site : Site)
  | schedule (t : STick) (accepted : Bool)
  | event (e : BEvent) (accepted : Bool)
  | newBE (id : Nat)
  deriving Repr

structure St where
  world : Pos → BS
  gameTime : Int := 0
  subTick : Nat := 0
  ticks : List STick := []          -- pending scheduled block ticks (dedupe set = their (pos,type) keys)
  events : List BEvent := []        -- block-event queue (FIFO, dedupe)
  handling : Bool := false          -- ServerLevel.handlingTick
  bes : Array BE := #[]             -- block-entity heap (object identity = index)
  beMap : Pos → Option Nat := fun _ => none        -- LevelChunk.blockEntities
  wr : Array (Option Nat) := #[]    -- ticker wrappers: bound BE (none = NULL_TICKER)
  tickerAt : Pos → Option Nat := fun _ => none     -- LevelChunk.tickersInLevel
  tickers : List Nat := []          -- Level.blockEntityTickers (wrapper ids)
  pendingT : List Nat := []         -- Level.pendingBlockEntityTickers
  tickingBE : Bool := false         -- Level.tickingBlockEntities
  upStack : List Upd := []          -- CollectingNeighborUpdater.stack (head = top)
  upAdded : List Upd := []          -- addedThisLayer
  upCount : Nat := 0
  oos : Option String := none       -- out-of-scope flag (ASSUMPTIONS sec. 6)
  log : List Change := []           -- ghost provenance log (newest first)

namespace St

/-- Level.getBlockState [Level:353-360]; world = Z^3 (user decision), no out-of-range case. -/
def get (s : St) (p : Pos) : BS := s.world p

def hasTick (s : St) (p : Pos) (t : BType) : Bool :=
  s.ticks.any (fun q => q.pos == p && q.type == t)

/-- SignalGetter.getDirectSignalTo [SignalGetter:17-46] (max over D,U,N,S,W,E; early exit irrelevant). -/
def directSignalTo (s : St) (p : Pos) : Nat :=
  Dir.values.foldl (fun acc d => max acc ((s.get (p.rel d)).directSignal d)) 0

/-- SignalGetter.getSignal [SignalGetter:65-69]. -/
def signalAt (s : St) (p : Pos) (d : Dir) : Nat :=
  let st := s.get p
  if st.conductor then max (st.signal d) (s.directSignalTo p) else st.signal d

def hasSignal (s : St) (p : Pos) (d : Dir) : Bool := decide (s.signalAt p d > 0)

/-- SignalGetter.hasNeighborSignal [SignalGetter:76-88]. -/
def hasNeighborSignal (s : St) (p : Pos) : Bool :=
  Dir.values.any (fun d => s.hasSignal (p.rel d) d)

/-- PistonBaseBlock.getNeighborSignal [PistonBaseBlock:116-136] (quasi-connectivity). -/
def pistonSignal (s : St) (p : Pos) (facing : Dir) : Bool :=
  Dir.values.any (fun d => d != facing && s.hasSignal (p.rel d) d) ||
  s.hasSignal p .down ||
  Dir.values.any (fun d => d != .down && s.hasSignal ((p.up).rel d) d)

/-- PistonBaseBlock.isPushable [PistonBaseBlock:213-255]. -/
def isPushable (s : St) (st : BS) (p : Pos) (dir : Dir) (allowDestroy : Bool) (conn : Dir) : Bool :=
  -- world = Z^3 (user decision): height/border checks [PistonBaseBlock:218-229] removed
  if st.isAir then true
  else match st with
    | .piston _ _ ext => if ext then false else !st.hasBE
    | _ =>
      if st.unbreakable then false
      else match st.pushReaction with
        | .immoveable => false
        | .popped => allowDestroy
        | .push => dir == conn
        | .pushPull => !st.hasBE

/-- PistonHeadBlock.isFittingBase [PistonHeadBlock:57-60]. -/
def fittingBase (head : BS) (base : BS) : Bool :=
  match head, base with
  | .head hs hf _, .piston bs bf true => hs == bs && hf == bf
  | _, _ => false

/-- PistonHeadBlock.canSurvive [PistonHeadBlock:99-102]. -/
def headSurvives (s : St) (head : BS) (p : Pos) : Bool :=
  let base := s.get (p.rel head.facing.opp)
  fittingBase head base ||
  (match base with | .moving _ f => f == head.facing | _ => false)

/-- NoteBlock.setInstrument [NoteBlock:47-56]. -/
def noteInstrument (s : St) (p : Pos) : Instr :=
  let above := (s.get p.up).instrument
  if above.worksAbove then above
  else
    let below := (s.get p.down).instrument
    if below.worksAbove then .harp else below

end St

end UM
