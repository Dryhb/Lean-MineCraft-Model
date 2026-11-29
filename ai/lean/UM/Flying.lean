/-
  UM.Flying : semantics without a fixed fuel constant, translation of states, flying machines,
  and the engine-level speed statement.
-/
import UM.Tick
import UM.Myren

namespace UM

/-! ## Semantics: a game tick happens if SOME fuel suffices (ASSUMPTIONS D1) -/

/-- One game tick from `s` to `s'`, with no out-of-scope event. -/
def Step (s s' : St) : Prop :=
  s.oos = none ∧ ∃ n, ((serverTick n).run s).2 = s' ∧ s'.oos = none

/-- `Reach k s s'`: k game ticks. -/
def Reach : Nat → St → St → Prop
  | 0, s, s' => s' = s
  | k+1, s, s' => ∃ m, Step s m ∧ Reach k m s'

/-! ## Translation -/

abbrev Vec := Myren.V3

def Pos.shift (v : Vec) (p : Pos) : Pos := ⟨p.x + v.x, p.y + v.y, p.z + v.z⟩
def Pos.unshift (v : Vec) (p : Pos) : Pos := ⟨p.x - v.x, p.y - v.y, p.z - v.z⟩

/-! ## Observable internal state
  Everything the future depends on, with: absolute times made relative to the game time, sub-tick
  numbers replaced by their order, block-entity / ticker identities replaced by their rank in the ticker
  list, dead objects and the ghost log dropped. Between ticks the neighbour-update stack is empty. -/

structure ObsBE where
  pos : Pos
  cached : BS
  moved : BS
  dir : Dir
  extending : Bool
  source : Bool
  progress : Nat
  progressO : Nat
  age : Int            -- gameTime - lastTicked
  hasLevel : Bool
  deriving DecidableEq, Repr

structure ObsTick where
  pos : Pos
  type : BType
  delay : Int          -- trigger - gameTime
  prio : Int
  deriving DecidableEq, Repr

structure Obs where
  world : Pos → BS
  ticks : List ObsTick           -- in (sub-tick) order
  events : List BEvent
  /-- live tickers, in list order then pending order: (bound BE or none, in-pending?) -/
  tickerBEs : List (Option ObsBE × Bool)
  /-- which live ticker slot (rank) a position's chunk map points to -/
  tickerAt : Pos → Option Nat
  /-- block-entity map: the BE stored at a position, if live -/
  beAt : Pos → Option ObsBE
  handling : Bool
  upEmpty : Bool

def obsBE (gt : Int) (b : BE) : ObsBE :=
  { pos := b.pos, cached := b.cached, moved := b.moved, dir := b.dir, extending := b.extending,
    source := b.source, progress := b.progress, progressO := b.progressO, age := gt - b.lastTicked,
    hasLevel := b.hasLevel }

def St.obs (s : St) : Obs :=
  let slots := s.tickers.map (fun w => (w, false)) ++ s.pendingT.map (fun w => (w, true))
  let liveBE : Option Nat → Option ObsBE := fun o => match o with
    | some id => let b := s.bes[id]!; if b.removed then none else some (obsBE s.gameTime b)
    | none => none
  { world := s.world
    ticks := (sortByKey (fun (t : STick) => (t.sub, 0)) s.ticks).map
               (fun t => { pos := t.pos, type := t.type, delay := t.trigger - s.gameTime, prio := t.prio })
    events := s.events
    tickerBEs := slots.map (fun (w, pend) => (liveBE (s.wr[w]?.getD none), pend))
    tickerAt := fun p => (s.tickerAt p).bind (fun w => slots.findIdx? (·.1 == w))
    beAt := fun p => liveBE (s.beMap p)
    handling := s.handling
    upEmpty := s.upStack.isEmpty && s.upAdded.isEmpty && s.upCount == 0 }

def ObsBE.shift (v : Vec) (b : ObsBE) : ObsBE := { b with pos := b.pos.shift v }

/-- The observable state translated by v. -/
def Obs.shift (v : Vec) (o : Obs) : Obs :=
  { world := fun p => o.world (p.unshift v)
    ticks := o.ticks.map (fun t => { t with pos := t.pos.shift v })
    events := o.events.map (fun e => { e with pos := e.pos.shift v })
    tickerBEs := o.tickerBEs.map (fun (b, pend) => (b.map (ObsBE.shift v), pend))
    tickerAt := fun p => o.tickerAt (p.unshift v)
    beAt := fun p => (o.beAt (p.unshift v)).map (ObsBE.shift v)
    handling := o.handling
    upEmpty := o.upEmpty }

/-- Equality of observable states (functions compared pointwise). -/
def Obs.Eq (a b : Obs) : Prop :=
  (∀ p, a.world p = b.world p) ∧ a.ticks = b.ticks ∧ a.events = b.events ∧ a.tickerBEs = b.tickerBEs ∧
  (∀ p, a.tickerAt p = b.tickerAt p) ∧ (∀ p, a.beAt p = b.beAt p) ∧ a.handling = b.handling ∧
  a.upEmpty = b.upEmpty

/-! ## Flying machines -/

/-- Finitely many non-air cells, at least one. -/
def St.FiniteNonempty (s : St) : Prop :=
  (∃ L : List Pos, ∀ p, s.world p ≠ .air → p ∈ L) ∧ (∃ p, s.world p ≠ .air)

/-- A flying machine: a finite non-empty state that, after T > 0 game ticks, is the same observable
    state translated by v. -/
def FlyingMachine (s : St) (T : Nat) (v : Vec) : Prop :=
  0 < T ∧ s.FiniteNonempty ∧ ∃ s', Reach T s s' ∧ Obs.Eq s'.obs (s.obs.shift v)

/-! ## Two versions: with and without 0-tick placements -/

/-- A 0-tick placement: a non-source moving block entity is finished early by finalTick
    (sticky-piston block dropping, or a moving block overwritten), so its block lands instantly. -/
def Change.isZeroTick : Change → Bool
  | .write _ _ _ .finalTickPlace => true
  | _ => false

def zeroTicks (s : St) : Nat := (s.log.filter Change.isZeroTick).length

/-- One tick with no 0-tick placement. -/
def StepNZT (s s' : St) : Prop := Step s s' ∧ zeroTicks s' = zeroTicks s

def ReachNZT : Nat → St → St → Prop
  | 0, s, s' => s' = s
  | k+1, s, s' => ∃ m, StepNZT s m ∧ ReachNZT k m s'

/-- A flying machine whose period never uses a 0-tick placement. -/
def FlyingMachineNZT (s : St) (T : Nat) (v : Vec) : Prop :=
  0 < T ∧ s.FiniteNonempty ∧ ∃ s', ReachNZT T s s' ∧ Obs.Eq s'.obs (s.obs.shift v)

/-- MAIN TARGET (no 0-tick), Myren: |v|_1 / T <= 4/13 blocks per game tick = 12/13 * 20/3 b/s. -/
def SpeedBoundNZT : Prop :=
  ∀ s T v, FlyingMachineNZT s T v → 13 * v.norm1 ≤ 4 * T

/-- 0-tick-including version: same inequality for every flying machine. OPEN (may be false:
    Myren's Assumption 3 fails for 0-tick placements). Kept as a statement only. -/
def SpeedBound0 : Prop :=
  ∀ s T v, FlyingMachine s T v → 13 * v.norm1 ≤ 4 * T

end UM
