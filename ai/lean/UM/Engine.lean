/-
  UM.Engine : the server-side mechanics, transcribed from the Java control flow.
  One mutual block of fuelled functions in `StateM St`; every function decreases the fuel by one per call and
  sets `St.oos` when it runs out (ASSUMPTIONS D1). Tags [File:line] point to ../src/net/minecraft/....
  Flags (Block:90-103): 1 NEIGHBORS, 2 CLIENTS, 4 INVISIBLE, 16 KNOWN_SHAPE, 32 SUPPRESS_DROPS, 64 MOVE_BY_PISTON,
  128 SKIP_SHAPE_UPDATE_ON_WIRE, 256 SKIP_BLOCK_ENTITY_SIDEEFFECTS, 512 SKIP_ON_PLACE.
-/
import UM.Resolver
import UM.HashOrder

namespace UM

abbrev M := StateM St

/-! ## Primitive (non-recursive) operations -/

def setOos (r : String) : M Unit :=
  modify fun s => if s.oos.isNone then { s with oos := some r } else s

def outOfFuel {α} [Inhabited α] : M α := do setOos "fuel"; return default

def getS (p : Pos) : M BS := return (← get).get p

def bit (flags k : Nat) : Bool := flags &&& k != 0

/-- `flags & ~k` for a non-negative flag word. -/
def clr (flags k : Nat) : Nat := flags - (flags &&& k)

def updFun {β} (f : Pos → β) (p : Pos) (v : β) : Pos → β := fun q => if q = p then v else f q

/-- LevelChunkSection.setBlockState: the raw cell write (+ ghost log). -/
def writeCell (site : Site) (p : Pos) (old new : BS) : M Unit :=
  modify fun s => { s with world := updFun s.world p new, log := .write p old new site :: s.log }

/-- ScheduledTickAccess.scheduleTick [ScheduledTickAccess:21-23] = createTick [LevelAccessor:36-38]
    (subTickOrder = Level.subTickCount++ [Level:1090-1092], consumed even if the tick is dropped)
    + LevelChunkTicks.schedule [LevelChunkTicks:53-57] (dropped if (pos,type) already pending). -/
def scheduleTick (p : Pos) (t : BType) (delay : Int) : M Unit :=
  modify fun s =>
    let tk : STick := { pos := p, type := t, trigger := s.gameTime + delay, prio := 0, sub := s.subTick }
    let acc := !s.hasTick p t
    { s with subTick := s.subTick + 1, ticks := if acc then s.ticks ++ [tk] else s.ticks,
             log := .schedule tk acc :: s.log }

/-- ServerLevel.blockEvent [ServerLevel:1266-1268]: ObjectLinkedOpenHashSet.add (no re-insert of an equal event). -/
def blockEvent (e : BEvent) : M Unit :=
  modify fun s =>
    let acc := !s.events.contains e
    { s with events := if acc then s.events ++ [e] else s.events, log := .event e acc :: s.log }

def beOf (id : Nat) : M BE := return (← get).bes[id]!

def beSet (id : Nat) (f : BE → BE) : M Unit :=
  modify fun s => { s with bes := s.bes.modify id f }

/-- Level.getBlockEntity [Level:691-699] -> LevelChunk.getBlockEntity(IMMEDIATE) [LevelChunk:371-396].
    A removed-flagged entry is dropped from the map; an absent one would be created by newBlockEntity, which
    returns null for MOVING_PISTON [MovingPistonBlock:47-49] (no other block here has a block entity). -/
def getBE (p : Pos) : M (Option Nat) := do
  let s ← get
  match s.beMap p with
  | none => return none
  | some id =>
    if s.bes[id]!.removed then
      modify fun s => { s with beMap := updFun s.beMap p none }
      return none
    else return some id

/-- LevelChunk.removeBlockEntityTicker [LevelChunk:506-511]. -/
def removeTicker (p : Pos) : M Unit :=
  modify fun s => match s.tickerAt p with
    | none => s
    | some w => { s with tickerAt := updFun s.tickerAt p none, wr := s.wr.set! w none }

/-- Level.removeBlockEntity [Level:708-712] -> LevelChunk.removeBlockEntity [LevelChunk:475-489]. -/
def removeBlockEntity (p : Pos) : M Unit := do
  let s ← get
  match s.beMap p with
  | some id =>
    modify fun s => { s with beMap := updFun s.beMap p none }
    beSet id fun b => { b with removed := true }
  | none => pure ()
  removeTicker p

/-- LevelChunk.updateBlockEntityTicker [LevelChunk:721-741]: an existing wrapper at the position is REBOUND
    (keeps its slot in the global list); otherwise a new wrapper is appended (to pending while ticking BEs). -/
def updateTicker (id : Nat) : M Unit := do
  let s ← get
  let be := s.bes[id]!
  match be.cached with
  | .moving .. =>   -- MovingPistonBlock.getTicker [MovingPistonBlock:63-66] non-null
    match s.tickerAt be.pos with
    | some w => modify fun s => { s with wr := s.wr.set! w (some id) }
    | none =>
      modify fun s =>
        let w := s.wr.size
        { s with wr := s.wr.push (some id), tickerAt := updFun s.tickerAt be.pos (some w),
                 tickers := if s.tickingBE then s.tickers else s.tickers ++ [w],
                 pendingT := if s.tickingBE then s.pendingT ++ [w] else s.pendingT }
  | _ => removeTicker be.pos

/-- new PistonMovingBlockEntity [PistonMovingBlockEntity:52-65] (heap allocation only). -/
def newBE (p : Pos) (cached moved : BS) (dir : Dir) (ext src : Bool) : M Nat :=
  modifyGet fun s =>
    let id := s.bes.size
    (id, { s with bes := s.bes.push { pos := p, cached, moved, dir, extending := ext, source := src },
                  log := .newBE id :: s.log })

/-- Level.setBlockEntity [Level:701-706] -> LevelChunk.addAndRegisterBlockEntity [LevelChunk:398-408]
    -> LevelChunk.setBlockEntity [LevelChunk:425-454]. If the cell holds no BE-block, the BE is NOT stored
    (warning) but its ticker is still registered (it never ticks: no level). -/
def setBlockEntity (id : Nat) : M Unit := do
  let s ← get
  let be := s.bes[id]!
  let st := s.get be.pos
  if st.hasBE then
    beSet id fun b => { b with cached := st, hasLevel := true, removed := false }
    let prev := s.beMap be.pos
    modify fun s => { s with beMap := updFun s.beMap be.pos (some id) }
    match prev with
    | some j => if j != id then beSet j fun b => { b with removed := true }
    | none => pure ()
  updateTicker id

/-- PistonHeadBlock.updateShape [PistonHeadBlock:83-96], ObserverBlock.updateShape + startSignal
    [ObserverBlock:56-78], NoteBlock.updateShape [NoteBlock:63-78]; others: default (state unchanged). -/
def updateShape (st : BS) (p : Pos) (d : Dir) (_np : Pos) (_ns : BS) : M BS := do
  let s ← get
  match st with
  | .observer f false =>
    if f == d && !s.hasTick p .observer then scheduleTick p .observer 2
    return st
  | .head .. =>
    if d.opp == st.facing && !s.headSurvives st p then return .air else return st
  | .noteBlock _ k pw =>
    if d.axis == .y then return .noteBlock (s.noteInstrument p) k pw else return st
  | _ => return st

/-- Block.updateFromNeighbourShapes [Block:194-204] (live neighbour states, shape order). -/
def updateFromNeighbourShapes (st : BS) (p : Pos) : M BS :=
  shapeOrder.foldlM (fun acc d => do
    let np := p.rel d
    updateShape acc p d np (← getS np)) st

/-- NoteBlock.playNote [NoteBlock:94-99]. -/
def playNote (st : BS) (p : Pos) : M Unit := do
  let s ← get
  match st with
  | .noteBlock i _ _ =>
    if i.worksAbove || (s.get p.up).isAir then blockEvent ⟨p, .noteBlock, 0, 0⟩
  | _ => pure ()

/-! ## The fuelled mutual engine -/

mutual

/-- Level.setBlock(pos, state, flags, limit) [Level:216-262]. -/
def setBlock : Nat → Site → Pos → BS → Nat → Int → M Bool
  | 0, _, _, _, _, _ => outOfFuel
  | n+1, site, p, st, flags, limit => do
    match ← chunkSet n site p st flags with
    | none => return false                                             -- [228-230]
    | some old =>
      if (← getS p) == st then                                         -- [232-233]
        if bit flags 1 then updateNeighborsAt n p old.btype            -- [244-249] (no analog output, E5)
        if !bit flags 16 && limit > 0 then                             -- [251-256] flags & -34
          updateNeighbourShapes n st p (clr flags 33) (limit - 1)
      return true

/-- LevelChunk.setBlockState [LevelChunk:271-354]; returns the old state or none (= null). -/
def chunkSet : Nat → Site → Pos → BS → Nat → M (Option BS)
  | 0, _, _, _, _ => outOfFuel
  | n+1, site, p, st, flags => do
    let old ← getS p
    if old == st then return none                                      -- [274-277] (P5), [283-285]
    writeCell site p old st                                            -- [282]
    let changed := old.btype != st.btype                               -- [307]
    let moved := bit flags 64                                          -- [308]
    if changed && old.hasBE then                                       -- [310-319]
      if !bit flags 256 then
        match ← getBE p with
        | some id => beFinalTick n id                                  -- preRemoveSideEffects [PistonMovingBlockEntity:283-285]
        | none => pure ()
      removeBlockEntity p
    if changed && (bit flags 1 || moved) then affectRemoval n old p moved   -- [321-323]
    if (← getS p).btype != st.btype then return none                   -- [325-327]
    if !bit flags 512 then onPlace n st p old moved                    -- [329-331]
    if st.hasBE && (← getS p).btype == st.btype then                   -- [333-350]
      match ← getBE p with
      | none => pure ()                                                -- newBlockEntity = null
      | some id => do beSet id fun b => { b with cached := st }; updateTicker id
    return some old

/-- BlockState.onPlace dispatch. Piston [PistonBaseBlock:79-86]; observer [ObserverBlock:113-122]. -/
def onPlace : Nat → BS → Pos → BS → Bool → M Unit
  | 0, _, _, _, _ => outOfFuel
  | n+1, st, p, old, _moved => do
    match st with
    | .piston .. =>
      if old.btype != st.btype then
        if (← getBE p).isNone then checkIfExtend n p st
    | .observer f true =>
      if old.btype != .observer && !(← get).hasTick p .observer then
        let ns := BS.observer f false
        discard <| setBlock n .observerReset p ns 18 512
        updateNeighborsInFront n p ns
    | _ => pure ()

/-- affectNeighborsAfterRemoval dispatch. Observer [ObserverBlock:124-129]; head [PistonHeadBlock:74-80]. -/
def affectRemoval : Nat → BS → Pos → Bool → M Unit
  | 0, _, _, _ => outOfFuel
  | n+1, st, p, _moved => do
    match st with
    | .observer f true =>
      if (← get).hasTick p .observer then updateNeighborsInFront n p (.observer f false)
    | .head .. =>
      let bp := p.rel st.facing.opp
      if St.fittingBase st (← getS bp) then discard <| destroyBlock n bp true 512
    | _ => pure ()

/-- neighborChanged dispatch (NeighborUpdater.executeUpdate [NeighborUpdater:61-93]).
    Piston [PistonBaseBlock:70-77]; head [PistonHeadBlock:104-113]; lamp [RedstoneLampBlock:28-42];
    note block [NoteBlock:80-92]; all others: default no-op [BlockBehaviour:155-158]. -/
def neighborChanged : Nat → BS → Pos → BType → Bool → M Unit
  | 0, _, _, _, _ => outOfFuel
  | n+1, st, p, src, _moved => do
    let s ← get
    match st with
    | .piston .. => checkIfExtend n p st
    | .head .. => if s.headSurvives st p then addAndRun n (.simple (p.rel st.facing.opp) src)
    | .lamp lit =>
      let sig := s.hasNeighborSignal p
      if lit != sig then
        if lit then scheduleTick p .lamp 4
        else discard <| setBlock n .lampOn p (.lamp true) 2 512
    | .noteBlock i k pw =>
      let sig := s.hasNeighborSignal p
      if sig != pw then
        if sig then playNote st p
        discard <| setBlock n .noteToggle p (.noteBlock i k sig) 3 512
    | .trapdoor f top _ pw =>                                          -- [TrapDoorBlock neighborChanged]
      let sig := s.hasNeighborSignal p
      if sig != pw then discard <| setBlock n .trapdoorToggle p (.trapdoor f top sig sig) 2 512
    | _ => pure ()

/-- Block.updateOrDestroy [Block:212-229]. -/
def updateOrDestroy : Nat → BS → BS → Pos → Nat → Int → M Unit
  | 0, _, _, _, _, _ => outOfFuel
  | n+1, old, new, p, flags, limit => do
    if new != old then
      if new.isAir then discard <| destroyBlock n p (!bit flags 32) limit
      else discard <| setBlock n .shapeChange p new (clr flags 32) limit

/-- Level.destroyBlock [Level:274-293] (drops ignored, no fluids: replacement is AIR). -/
def destroyBlock : Nat → Pos → Bool → Int → M Bool
  | 0, _, _, _ => outOfFuel
  | n+1, p, _drop, limit => do
    if (← getS p).isAir then return false
    setBlock n .destroyBlock p .air 3 limit

/-- ServerLevel.updateNeighborsAt [ServerLevel:1176-1183] -> MultiNeighborUpdate, no skip. -/
def updateNeighborsAt : Nat → Pos → BType → M Unit
  | 0, _, _ => outOfFuel
  | n+1, p, blk => addAndRun n (.multi p blk updateOrder)

/-- BlockStateBase.updateNeighbourShapes [BlockBehaviour:735-742] -> Level.neighborShapeChanged [Level:320-329]. -/
def updateNeighbourShapes : Nat → BS → Pos → Nat → Int → M Unit
  | 0, _, _, _, _ => outOfFuel
  | n+1, st, p, flags, limit =>
    shapeOrder.forM fun d => addAndRun n (.shape d.opp st (p.rel d) p flags limit)

/-- CollectingNeighborUpdater.addAndRun [CollectingNeighborUpdater:68-85]. -/
def addAndRun : Nat → Upd → M Unit
  | 0, _ => outOfFuel
  | n+1, u => do
    let s ← get
    let running := s.upCount > 0
    -- max-chained-neighbor-updates taken as infinite (user decision)
    modify fun s => { s with upCount := s.upCount + 1 }
    if running then modify fun s => { s with upAdded := s.upAdded ++ [u] }
    else modify fun s => { s with upStack := u :: s.upStack }
    if !running then runUpdates n

/-- runUpdates [CollectingNeighborUpdater:87-112], outer loop. -/
def runUpdates : Nat → M Unit
  | 0 => outOfFuel
  | n+1 => do
    let s ← get
    if s.upStack.isEmpty && s.upAdded.isEmpty then
      modify fun s => { s with upStack := [], upAdded := [], upCount := 0 }   -- finally [107-111]
    else
      -- [90-94] push addedThisLayer in reverse: first-added ends on top
      modify fun s => { s with upStack := s.upAdded ++ s.upStack, upAdded := [] }
      innerRun n
      runUpdates n

/-- `while (addedThisLayer.isEmpty()) { if (!top.runNext()) { pop; break } }` [CollectingNeighborUpdater:95-105].
    Nothing touches the stack while runNext runs (count > 0 sends new updates to addedThisLayer). -/
def innerRun : Nat → M Unit
  | 0 => outOfFuel
  | n+1 => do
    match (← get).upStack with
    | [] => pure ()
    | top :: _ =>
      match ← runNext n top with
      | none => modify fun s => { s with upStack := s.upStack.drop 1 }
      | some top' =>
        modify fun s => { s with upStack := top' :: s.upStack.drop 1 }
        if (← get).upAdded.isEmpty then innerRun n

/-- runNext of the three update kinds [CollectingNeighborUpdater:147-169, 192-194, 205-208];
    returns the updated entry if it has more to do. -/
def runNext : Nat → Upd → M (Option Upd)
  | 0, _ => outOfFuel
  | n+1, u => do
    match u with
    | .simple p src =>
      neighborChanged n (← getS p) p src false
      return none
    | .multi src blk [] => return none
    | .multi src blk (d :: rest) =>
      let np := src.rel d
      neighborChanged n (← getS np) np blk false
      return (if rest.isEmpty then none else some (.multi src blk rest))
    | .shape dir ns p np flags limit =>
      -- NeighborUpdater.executeShapeUpdate [NeighborUpdater:36-59] (flag 128 only matters for wire)
      let cur ← getS p
      let new ← updateShape cur p dir np ns
      updateOrDestroy n cur new p flags limit
      return none

/-- ObserverBlock.updateNeighborsInFront [ObserverBlock:80-86]. -/
def updateNeighborsInFront : Nat → Pos → BS → M Unit
  | 0, _, _ => outOfFuel
  | n+1, p, st => do
    let d := st.facing
    let op := p.rel d.opp
    addAndRun n (.simple op .observer)
    addAndRun n (.multi op .observer (updateOrder.filter (· != d)))

/-- PistonBaseBlock.checkIfExtend [PistonBaseBlock:93-114]. -/
def checkIfExtend : Nat → Pos → BS → M Unit
  | 0, _, _ => outOfFuel
  | _+1, p, st => do
    let s ← get
    match st with
    | .piston _ dir extended =>
      let ext := s.pistonSignal p dir
      if ext && !extended then
        match resolve s p dir true with
        | none => setOos "resolver fuel"
        | some (true, _) => blockEvent ⟨p, st.btype, 0, dir.data3d⟩
        | some (false, _) => pure ()
      else if !ext && extended then
        let pp := p.rel dir 2
        let mut ev := 1
        match s.get pp with
        | .moving _ f =>
          if f == dir then
            match ← getBE pp with
            | some id =>
              let be ← beOf id
              let s ← get
              if be.extending && (decide (be.progressO < 1) || s.gameTime == be.lastTicked || s.handling) then
                ev := 2
            | none => pure ()
        | _ => pure ()
        blockEvent ⟨p, st.btype, ev, dir.data3d⟩
    | _ => pure ()

/-- BlockState.triggerEvent dispatch: piston [PistonBaseBlock:139-211]; note block = sound only, true
    [NoteBlock:140-168]; moving piston = BaseEntityBlock [BaseEntityBlock:19-23] (BE.triggerEvent = false);
    others false [BlockBehaviour:214]. -/
def triggerEvent : Nat → BS → Pos → Nat → Nat → M Bool
  | 0, _, _, _, _ => outOfFuel
  | n+1, st, p, b0, b1 => do
    match st with
    | .piston sticky dir _ =>
      let extendedState := BS.piston sticky dir true
      let sig := (← get).pistonSignal p dir
      if sig && (b0 == 1 || b0 == 2) then                               -- [143-147]
        discard <| setBlock n .pistonRecheck p extendedState 2 512
        return false
      if !sig && b0 == 0 then return false                               -- [149-151]
      if b0 == 0 then                                                    -- [155-161]
        if !(← moveBlocks n p dir sticky true) then return false
        discard <| setBlock n .pistonExtended p extendedState 67 512
        return true
      else if b0 == 1 || b0 == 2 then                                    -- [163-208]
        match ← getBE (p.rel dir) with
        | some id => beFinalTick n id
        | none => pure ()
        let mp := BS.moving sticky dir
        discard <| setBlock n .pistonToMoving p mp 276 512
        let id ← newBE p mp (.piston sticky (Dir.from3d (b1 &&& 7)) false) dir false true
        setBlockEntity id
        updateNeighborsAt n p .moving
        updateNeighbourShapes n mp p 2 512
        if sticky then
          let two := p.rel dir 2
          let ms ← getS two
          let mut piece := false
          match ms with
          | .moving .. =>
            match ← getBE two with
            | some j =>
              let e ← beOf j
              if e.dir == dir && e.extending then
                beFinalTick n j
                piece := true
            | none => pure ()
          | _ => pure ()
          if !piece then
            let s ← get
            if b0 != 1 || ms.isAir || !s.isPushable ms two dir.opp false dir
               || (ms.pushReaction != .pushPull && ms.btype != .piston && ms.btype != .stickyPiston) then
              discard <| setBlock n .removeBlock (p.rel dir) .air 3 512      -- removeBlock [Level:268-271]
            else discard <| moveBlocks n p dir sticky false
        else
          discard <| setBlock n .removeBlock (p.rel dir) .air 3 512
        return true
      else return true
    | .noteBlock .. => return true
    | .moving .. => do discard <| getBE p; return false
    | _ => return false

/-- PistonBaseBlock.moveBlocks [PistonBaseBlock:257-357]. -/
def moveBlocks : Nat → Pos → Dir → Bool → Bool → M Bool
  | 0, _, _, _, _ => outOfFuel
  | n+1, pistonPos, dir, sticky, extending => do   -- sticky = this.isSticky
    let armPos := pistonPos.rel dir
    if !extending then                                                   -- [259-261]
      match ← getS armPos with
      | .head .. => discard <| setBlock n .armToAir armPos .air 276 512
      | _ => pure ()
    match resolve (← get) pistonPos dir extending with                  -- [263-266]
    | none => setOos "resolver fuel"; return false
    | some (false, _) => return false
    | some (true, r) =>
      let toPush := r.toPush
      let toDestroy := r.toDestroy
      let s0 ← get
      let shapes := toPush.map s0.get                                   -- [268-276]
      let entries := toPush.zip shapes                                  -- deleteAfterMove puts
      let pushDir := if extending then dir else dir.opp
      let mut toUpdate : List BS := []
      let mut removed : List Pos := []
      for pos in toDestroy.reverse do                                    -- [283-295]
        let st ← getS pos
        discard <| setBlock n .destroyPopped pos .air 18 512
        toUpdate := toUpdate ++ [st]
      for (pos, shape) in entries.reverse do                             -- [297-306]
        let bs ← getS pos
        let dest := pos.rel pushDir
        removed := removed ++ [dest]
        let actual := BS.moving false dir                                -- TYPE stays DEFAULT [302]
        discard <| setBlock n .pushMoving dest actual 324 512
        let id ← newBE dest actual shape dir extending false
        setBlockEntity id
        toUpdate := toUpdate ++ [bs]
      if extending then                                                  -- [308-318]
        let headSt := BS.head sticky dir false
        let mp := BS.moving sticky dir
        removed := removed ++ [armPos]
        discard <| setBlock n .headMoving armPos mp 324 512
        let id ← newBE armPos mp headSt dir true true
        setBlockEntity id
      match hmIterOrder entries removed with                             -- HashMap order (L1)
      | none => setOos "hashmap treeify"; return false
      | some order =>
        for (pos, _) in order do                                         -- [322-324]
          discard <| setBlock n .vacate pos .air 82 512
        for (pos, _) in order do                                         -- [326-332] (indirect: no-op)
          updateNeighbourShapes n .air pos 2 512
        let mut idx := 0
        for pos in toDestroy.reverse do                                  -- [337-346]
          let st := toUpdate.getD idx .air
          idx := idx + 1
          affectRemoval n st pos false
          updateNeighborsAt n pos st.btype
        for pos in toPush.reverse do                                     -- [348-350]
          updateNeighborsAt n pos (toUpdate.getD idx .air).btype
          idx := idx + 1
        if extending then updateNeighborsAt n armPos .head               -- [352-354]
        return true

/-- PistonMovingBlockEntity.finalTick [PistonMovingBlockEntity:259-280]. -/
def beFinalTick : Nat → Nat → M Unit
  | 0, _ => outOfFuel
  | n+1, id => do
    let be ← beOf id
    if be.hasLevel && be.progressO < 2 then
      beSet id fun b => { b with progress := 2, progressO := 2 }
      removeBlockEntity be.pos
      beSet id fun b => { b with removed := true }
      match ← getS be.pos with
      | .moving .. =>
        let ns ← if be.source then pure BS.air else updateFromNeighbourShapes be.moved be.pos
        -- ghost: a non-source finalTick places the moved block at once (0-tick placement)
        discard <| setBlock n (if be.source then .finalTick else .finalTickPlace) be.pos ns 3 512
        addAndRun n (.simple be.pos ns.btype)                            -- level.neighborChanged [274-277]
      | _ => pure ()

/-- PistonMovingBlockEntity.tick [PistonMovingBlockEntity:291-324] (server side; entities ignored, E2). -/
def beTick : Nat → Nat → M Unit
  | 0, _ => outOfFuel
  | n+1, id => do
    let gt := (← get).gameTime
    beSet id fun b => { b with lastTicked := gt, progressO := b.progress }
    let be ← beOf id
    if be.progressO ≥ 2 then
      removeBlockEntity be.pos                                           -- [298]
      beSet id fun b => { b with removed := true }
      match ← getS be.pos with
      | .moving .. =>
        let ns ← updateFromNeighbourShapes be.moved be.pos               -- [301]
        if ns.isAir then                                                 -- [302-304]
          discard <| setBlock n .landingAir be.pos be.moved 340 512
          updateOrDestroy n be.moved ns be.pos 3 512
        else                                                             -- [306-311] (no waterlogging)
          discard <| setBlock n .landing be.pos ns 67 512
          addAndRun n (.simple be.pos ns.btype)
      | _ => pure ()
    else
      beSet id fun b => { b with progress := min (b.progress + 1) 2 }    -- [316-322]

/-- ServerLevel.tickBlock [ServerLevel:829-834] -> BlockState.tick: observer [ObserverBlock:44-54],
    lamp [RedstoneLampBlock:44-49]; default no-op. -/
def blockTick : Nat → Pos → BType → M Unit
  | 0, _, _ => outOfFuel
  | n+1, p, t => do
    let st ← getS p
    if st.btype != t then return
    match st with
    | .observer f pw =>
      if pw then discard <| setBlock n .observerTick p (.observer f false) 2 512
      else
        discard <| setBlock n .observerTick p (.observer f true) 2 512
        scheduleTick p .observer 2
      updateNeighborsInFront n p st
    | .lamp true =>
      if !(← get).hasNeighborSignal p then discard <| setBlock n .lampOff p (.lamp false) 2 512
    | _ => pure ()

end

end UM
