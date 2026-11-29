/-
  UM.ModelFacts : known redstone behaviour, proved in the Lean model (MODEL_FACTS.md, items 1-50).
  Concrete facts run the engine on a tiny world and are checked by the kernel (`decide +kernel`, no native code,
  no extra axiom). General facts (G) are ordinary proofs. Coordinates: east = +x, up = +y, south = +z.
-/
import UM.Flying
import UM.Speed.Resolve
import UM.Speed.InvSlimeA
import UM.Speed.Final

namespace UM.Facts
open UM

set_option maxRecDepth 200000

/-! ## Helpers -/

/-- Fuel per engine call: plenty for these worlds (every run below also checks `oos = none`). -/
def F : Nat := 64
def P (x y z : Int) : Pos := ⟨x, y, z⟩
def o : Pos := P 0 0 0
/-- Run `pre` (external actions) then `k` game ticks, from the world `l`. -/
def runW (l : List (Pos × BS)) (pre : M Unit) (k : Nat) : St := ((do pre; runTicks F k).run (St.ofList l)).2
/-- Place a redstone block (flags 3) at `p`. -/
def rb (p : Pos) : M Unit := poke F p .redstoneBlock
def air (p : Pos) : M Unit := poke F p .air
def at' (s : St) (x y z : Int) : BS := s.world (P x y z)
def ok (s : St) : Bool := s.oos.isNone
def noteEvents (s : St) : Nat :=
  (s.log.filter (fun c => match c with | .event e true => e.type == .noteBlock | _ => false)).length
/-- The world of `t` equals the world of `s` shifted by `v`, on the box xs × ys × zs (in `s` coordinates). -/
def boxShift (s t : St) (v : Pos) (xs ys zs : List Int) : Bool :=
  xs.all fun x => ys.all fun y => zs.all fun z =>
    t.world (P (x + v.x) (y + v.y) (z + v.z)) == s.world (P x y z)
def rng (a b : Int) : List Int := (List.range (b - a + 1).toNat).map (fun (i : Nat) => a + (i : Int))

/-! ## A. Piston extension and retraction -/

/-- piston at o facing east, redstone block placed west of it -/
def wA1 (k : Nat) : St := runW [(o, .piston false .east false)] (rb (P (-1) 0 0)) k

/-- 1. A powered piston with air in front extends: after the event tick the base is extended and the head
    (a moving block) is in front; two ticks later the head is a normal head block. -/
theorem f01_extend :
    at' (wA1 1) 0 0 0 = .piston false .east true ∧ at' (wA1 1) 1 0 0 = .moving false .east ∧
    at' (wA1 3) 1 0 0 = .head false .east false ∧ ok (wA1 3) := by decide +kernel

def wA2 (k : Nat) : St := runW [(o, .piston false .east false), (P 1 0 0, .sandstone)] (rb (P (-1) 0 0)) k

/-- 2. Extension timing: event at tick 1; the pushed block is a moving block at the end of ticks 1 and 2 and
    a normal block at the end of tick 3. -/
theorem f02_timing :
    at' (wA2 0) 1 0 0 = .sandstone ∧ (wA2 0).events.length = 1 ∧
    at' (wA2 1) 2 0 0 = .moving false .east ∧ at' (wA2 2) 2 0 0 = .moving false .east ∧
    at' (wA2 3) 2 0 0 = .sandstone ∧ ok (wA2 3) := by decide +kernel

def row (n : Nat) : List (Pos × BS) := (List.range n).map (fun (i : Nat) => (P ((i : Int) + 1) 0 0, .sandstone))
def wA3 (n k : Nat) : St := runW ((o, .piston false .east false) :: row n) (rb (P (-1) 0 0)) k

/-- 3a. 12 blocks in a row are pushed; 13 are not (the piston does not even schedule an event). -/
theorem f03_limit :
    at' (wA3 12 3) 1 0 0 = .head false .east false ∧ at' (wA3 12 3) 13 0 0 = .sandstone ∧ ok (wA3 12 3) ∧
    (wA3 13 0).events = [] ∧ at' (wA3 13 3) 0 0 0 = .piston false .east false ∧
    at' (wA3 13 3) 1 0 0 = .sandstone ∧ ok (wA3 13 3) := by decide +kernel

/-- 3b (G). Every successful resolve moves at most 12 blocks. -/
theorem f03_limit_G (s : St) (p : Pos) (d : Dir) (e : Bool) (r : RSt) (h : resolve s p d e = some (true, r)) :
    r.toPush.length ≤ 12 := (Speed.resolve_facts s p d e r h).2.2.1

/-- 4 (G). A resolve never moves the piston itself, an extended piston, a piston head or a moving block,
    and never destroys anything (no popped blocks in this block set). -/
theorem f04_unpushable (s : St) (p : Pos) (d : Dir) (e : Bool) (r : RSt) (h : resolve s p d e = some (true, r)) :
    r.toDestroy = [] ∧ ∀ q ∈ r.toPush, q ≠ p ∧ (∀ sk f sh, s.get q ≠ .head sk f sh) ∧
      (∀ sk f, s.get q ≠ .moving sk f) ∧ (∀ sk f, s.get q ≠ .piston sk f true) ∧ s.get q ≠ .air := by
  obtain ⟨h1, -, -, h4, -⟩ := Speed.resolve_facts s p d e r h
  refine ⟨h1, fun q hq => ?_⟩
  obtain ⟨hp, hne⟩ := h4 q hq
  refine ⟨hne, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> rw [hc] at hp <;> simp [Speed.Pushed] at hp

def wA5 (ext : Bool) (k : Nat) : St :=
  runW ([(o, .piston false .east false), (P 1 0 0, .piston false .up ext)] ++
        (if ext then [(P 1 1 0, .head false .up false)] else [])) (rb (P (-1) 0 0)) k

/-- 5. A retracted piston is pushed by another piston; an extended one blocks the push. -/
theorem f05_push_piston :
    at' (wA5 false 3) 2 0 0 = .piston false .up false ∧ at' (wA5 false 3) 0 0 0 = .piston false .east true ∧
    ok (wA5 false 3) ∧
    at' (wA5 true 3) 0 0 0 = .piston false .east false ∧ at' (wA5 true 3) 1 0 0 = .piston false .up true ∧
    ok (wA5 true 3) := by decide +kernel

/-- extend for 4 ticks, then remove the power, then `k` ticks -/
def wRet (sticky : Bool) (before : Nat) (k : Nat) : St :=
  runW [(o, .piston sticky .east false), (P 1 0 0, .sandstone)]
    (do rb (P (-1) 0 0); runTicks F before; air (P (-1) 0 0)) k

/-- 6. A non-sticky piston retracting leaves the pushed block where it is. -/
theorem f06_retract_normal :
    at' (wRet false 4 4) 0 0 0 = .piston false .east false ∧ at' (wRet false 4 4) 1 0 0 = .air ∧
    at' (wRet false 4 4) 2 0 0 = .sandstone ∧ ok (wRet false 4 4) := by decide +kernel

/-- 7. A sticky piston retracting pulls the block back. -/
theorem f07_retract_sticky :
    at' (wRet true 4 4) 0 0 0 = .piston true .east false ∧ at' (wRet true 4 4) 1 0 0 = .sandstone ∧
    at' (wRet true 4 4) 2 0 0 = .air ∧ ok (wRet true 4 4) := by decide +kernel

/-- 8. A 1-gt pulse: the sticky piston "spits" its block (it stays at the extended position). -/
theorem f08_spit :
    at' (wRet true 1 4) 0 0 0 = .piston true .east false ∧ at' (wRet true 1 4) 1 0 0 = .air ∧
    at' (wRet true 1 4) 2 0 0 = .sandstone ∧ ok (wRet true 1 4) := by decide +kernel

def wA9 (k : Nat) : St := runW [(o, .piston false .east false)] (rb (P 1 0 0)) k

/-- 9. A redstone block in front of a piston (its facing side) does not power it. -/
theorem f09_front :
    (wA9 0).events = [] ∧ at' (wA9 3) 0 0 0 = .piston false .east false ∧ ok (wA9 3) := by decide +kernel

/-- 10 (G). A piston whose front cell holds a moving block cannot extend. -/
theorem f10_moving_front (s : St) (p : Pos) (d : Dir) (sk : Bool) (f : Dir) (h : s.get (p.rel d) = .moving sk f) :
    resolve s p d true = some (false, {}) := by
  simp [resolve, h, St.isPushable, BS.isAir, BS.unbreakable, BS.pushReaction]

def wA11 (k : Nat) : St := runW [(o, .piston false .east true), (P 1 0 0, .head false .east false)] (air (P 1 0 0)) k

/-- 11. Removing a piston's head breaks the base. -/
theorem f11_head_removed : at' (wA11 0) 0 0 0 = .air ∧ ok (wA11 0) := by decide +kernel

def wA12 (k : Nat) : St :=
  runW [(o, .piston false .east true), (P 1 0 0, .head false .east false)] (bump F o) k

/-- 12. Retraction timing: the unpowered extended piston (given an update) retracts at tick 1: its base is a
    moving block at the end of ticks 1 and 2 and a retracted piston at the end of tick 3; the head is gone at once. -/
theorem f12_retract_timing :
    at' (wA12 1) 0 0 0 = .moving false .east ∧ at' (wA12 1) 1 0 0 = .air ∧
    at' (wA12 2) 0 0 0 = .moving false .east ∧ at' (wA12 3) 0 0 0 = .piston false .east false ∧
    ok (wA12 3) := by decide +kernel

/-! ## B. Quasi-connectivity and updates -/

def wQC (upd : Bool) (k : Nat) : St :=
  runW [(o, .piston false .east false), (P 0 2 0, .redstoneBlock)] (if upd then bump F o else pure ()) k

/-- 13. QC: a redstone block two above the piston powers it, once the piston gets an update. -/
theorem f13_qc : at' (wQC true 3) 0 0 0 = .piston false .east true ∧ ok (wQC true 3) := by decide +kernel

/-- 14. BUD: without an update the QC-powered piston stays retracted. -/
theorem f14_bud : at' (wQC false 5) 0 0 0 = .piston false .east false ∧ ok (wQC false 5) := by decide +kernel

/-- 15. Placing a redstone block next to a piston (flags 3) queues its block event in the same tick. -/
theorem f15_place_updates : (wA1 0).events = [⟨o, .piston, 0, Dir.east.data3d⟩] := by decide +kernel

def wB16 (k : Nat) : St :=
  runW [(o, .piston false .east true), (P 1 0 0, .head false .east false), (P (-1) 0 0, .redstoneBlock)]
    (air (P (-1) 0 0)) k

/-- 16. Removing the power source makes the extended piston retract. -/
theorem f16_unpower : at' (wB16 3) 0 0 0 = .piston false .east false ∧ at' (wB16 3) 1 0 0 = .air ∧
    ok (wB16 3) := by decide +kernel

def wB17 (k : Nat) : St :=
  runW [(o, .piston false .east false), (P 0 2 0, .redstoneBlock), (P 0 0 1, .observer .north false)]
    (blockTick F (P 0 0 1) .observer) k

/-- 17. An observer next to a QC-powered piston (its output pointing away) fires and turns off: it only sends
    shape updates to the piston, which stays retracted. -/
theorem f17_shape_no_bud :
    at' (wB17 0) 0 0 1 = .observer .north true ∧ at' (wB17 6) 0 0 0 = .piston false .east false ∧
    (wB17 6).events = [] ∧ ok (wB17 6) := by decide +kernel

def six : List (Pos × BS) :=
  [(P (-1) 0 0, .piston false .west false), (P 1 0 0, .piston false .east false),
   (P 0 (-1) 0, .piston false .down false), (P 0 1 0, .piston false .up false),
   (P 0 0 (-1), .piston false .north false), (P 0 0 1, .piston false .south false)]
def wB18 (k : Nat) : St := runW six (rb o) k

/-- 18. Neighbour-update order W, E, D, U, N, S is visible in the block-event queue. -/
theorem f18_order : (wB18 0).events.map (·.pos) = [P (-1) 0 0, P 1 0 0, P 0 (-1) 0, P 0 1 0, P 0 0 (-1), P 0 0 1] := by
  decide +kernel

/-! ## C. Power sources and conductors -/

def wC19 (k : Nat) : St := runW [(o, .piston false .east false), (P (-1) 0 0, .sandstone)] (rb (P (-2) 0 0)) k

/-- 19. A redstone block powers all 6 adjacent pistons; it does not power through a sandstone block. -/
theorem f19_rb_power :
    six.all (fun (p, b) => (wB18 3).world p == (match b with | .piston s f _ => .piston s f true | b => b)) ∧
    ok (wB18 3) ∧
    (wC19 0).events = [] ∧ at' (wC19 3) 0 0 0 = .piston false .east false ∧ ok (wC19 3) := by decide +kernel

def wC20 (k : Nat) : St :=
  runW [(o, .piston false .east false), (P (-1) 0 0, .sandstone), (P (-2) 0 0, .observer .west false)]
    (blockTick F (P (-2) 0 0) .observer) k

/-- 20. A powered observer strongly powers the sandstone behind it, which powers the piston next to it. -/
theorem f20_observer_strong :
    (wC20 0).events.map (·.pos) = [o] ∧ at' (wC20 1) 0 0 0 = .piston false .east true ∧ ok (wC20 1) := by
  decide +kernel

/-- 21 (G). Conductors. -/
theorem f21_conductors :
    BS.conductor .glass = false ∧ BS.conductor .redstoneBlock = false ∧ BS.conductor .honey = false ∧
    (∀ s f e, BS.conductor (.piston s f e) = false) ∧ (∀ f p, BS.conductor (.observer f p) = false) ∧
    BS.conductor .sandstone = true ∧ BS.conductor .slime = true ∧
    (∀ i n p, BS.conductor (.noteBlock i n p) = true) ∧ (∀ l, BS.conductor (.lamp l) = true) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, rfl, rfl, ?_, ?_⟩ <;> intros <;> rfl

def wC22 (k : Nat) : St :=
  runW [(o, .piston false .east false), (P 1 0 0, .redstoneBlock), (P 2 0 1, .piston false .south false)]
    (rb (P (-1) 0 0)) k

/-- 22. A pushed redstone block powers a piston at its new position only after landing (tick 3). -/
theorem f22_moving_rb :
    at' (wC22 2) 2 0 1 = .piston false .south false ∧ (wC22 2).events = [] ∧
    at' (wC22 3) 2 0 0 = .redstoneBlock ∧ (wC22 3).events.length = 1 ∧
    at' (wC22 4) 2 0 1 = .piston false .south true ∧ ok (wC22 4) := by decide +kernel

/-- 23 (G). An iron trapdoor is neither a power source nor a conductor. -/
theorem f23_trapdoor (f : Dir) (t o' pw : Bool) (d : Dir) :
    BS.signal (.trapdoor f t o' pw) d = 0 ∧ BS.directSignal (.trapdoor f t o' pw) d = 0 ∧
    BS.conductor (.trapdoor f t o' pw) = false := ⟨rfl, rfl, rfl⟩


/-! ## D. Observers -/

def wD24 (pk : Pos) (k : Nat) : St := runW [(P 0 0 1, .observer .north false)] (poke F pk .sandstone) k

/-- 24. An observer fires 2 gt after the watched block changes, and stays on for 2 gt. -/
theorem f24_observer_timing :
    at' (wD24 o 1) 0 0 1 = .observer .north false ∧ at' (wD24 o 2) 0 0 1 = .observer .north true ∧
    at' (wD24 o 3) 0 0 1 = .observer .north true ∧ at' (wD24 o 4) 0 0 1 = .observer .north false ∧
    ok (wD24 o 4) := by decide +kernel

/-- 25. A change beside the observer (east of it) is not seen: no tick is scheduled. -/
theorem f25_observer_side :
    (wD24 (P 1 0 1) 0).ticks = [] ∧ at' (wD24 (P 1 0 1) 4) 0 0 1 = .observer .north false ∧
    ok (wD24 (P 1 0 1) 4) := by decide +kernel

def wD26 (k : Nat) : St := runW [(o, .lamp false), (P 0 0 1, .observer .north false)] (rb (P (-1) 0 0)) k

/-- 26. An observer sees a state change of the watched block (a lamp turning on). -/
theorem f26_observer_state :
    at' (wD26 0) 0 0 0 = .lamp true ∧ at' (wD26 2) 0 0 1 = .observer .north true ∧ ok (wD26 2) := by
  decide +kernel

def wD27 (k : Nat) : St :=
  runW [(o, .observer .east false), (P 1 0 0, .observer .west false)] (scheduleTick o .observer 2) k
def key27 (s : St) : BS × BS × List (Pos × BType × Int) :=
  (s.world o, s.world (P 1 0 0), s.ticks.map (fun t => (t.pos, t.type, t.trigger - s.gameTime)))

/-- 27. Two observers facing each other form a clock of period 6 gt (A on 2 gt, B on 2 gt, both off 2 gt):
    the two cells and the pending ticks repeat with period 6 (checked over three periods). -/
theorem f27_clock :
    at' (wD27 2) 0 0 0 = .observer .east true ∧ at' (wD27 4) 1 0 0 = .observer .west true ∧
    at' (wD27 6) 0 0 0 = .observer .east false ∧ at' (wD27 6) 1 0 0 = .observer .west false ∧
    (List.range 18).all (fun t => key27 (wD27 (t + 2)) == key27 (wD27 (t + 8))) ∧ ok (wD27 26) := by
  decide +kernel

def wD28 (k : Nat) : St := runW [(o, .piston false .east false), (P 1 0 0, .observer .north false)] (rb (P (-1) 0 0)) k

/-- 28. An observer moved by a piston fires after it lands (lands at tick 3, powered at tick 5). -/
theorem f28_moved_observer :
    at' (wD28 3) 2 0 0 = .observer .north false ∧ at' (wD28 4) 2 0 0 = .observer .north false ∧
    at' (wD28 5) 2 0 0 = .observer .north true ∧ ok (wD28 5) := by decide +kernel

def wD29 (k : Nat) : St := runW [(o, .piston false .east false), (P 0 0 1, .observer .north false)] (rb (P (-1) 0 0)) k

/-- 29. An observer watching a piston fires when the piston extends (event tick 1, observer on at tick 3). -/
theorem f29_observer_piston :
    at' (wD29 2) 0 0 1 = .observer .north false ∧ at' (wD29 3) 0 0 1 = .observer .north true ∧
    ok (wD29 3) := by decide +kernel

/-! ## E. Lamps, note blocks, trapdoors -/

def wE30 (k : Nat) : St := runW [(o, .lamp false)] (rb (P (-1) 0 0)) k

/-- 30. A lamp turns on at once when powered. -/
theorem f30_lamp_on : at' (wE30 0) 0 0 0 = .lamp true ∧ ok (wE30 0) := by decide +kernel

def wE31 (k : Nat) : St := runW [(o, .lamp true), (P (-1) 0 0, .redstoneBlock)] (air (P (-1) 0 0)) k

/-- 31. A lamp turns off 4 gt after losing power. -/
theorem f31_lamp_off : at' (wE31 3) 0 0 0 = .lamp true ∧ at' (wE31 4) 0 0 0 = .lamp false ∧ ok (wE31 4) := by
  decide +kernel

def wE32 (k : Nat) : St :=
  runW [(o, .noteBlock .harp 0 false)] (do rb (P (-1) 0 0); runTicks F 2; bump F o; rb (P 0 0 (-1))) k

/-- 32. A note block plays once on the rising edge, not again on later updates while powered. -/
theorem f32_note_once : noteEvents (wE32 3) = 1 ∧ at' (wE32 3) 0 0 0 = .noteBlock .harp 0 true ∧ ok (wE32 3) := by
  decide +kernel

def wE33 (b : BS) : St := runW [(o, .noteBlock .harp 0 false)] (poke F (P 0 (-1) 0) b) 0

/-- 33. The instrument follows the block below (sandstone: basedrum, glass: hat). -/
theorem f33_instrument :
    at' (wE33 .sandstone) 0 0 0 = .noteBlock .basedrum 0 false ∧ at' (wE33 .glass) 0 0 0 = .noteBlock .hat 0 false := by
  decide +kernel

def wE34 (k : Nat) : St := runW [(o, .noteBlock .harp 0 false), (P 0 1 0, .glass)] (rb (P (-1) 0 0)) k

/-- 34. A note block with a block above does not play (but still becomes powered). -/
theorem f34_note_blocked : noteEvents (wE34 2) = 0 ∧ at' (wE34 2) 0 0 0 = .noteBlock .harp 0 true ∧ ok (wE34 2) := by
  decide +kernel

def wE35 (off : Bool) : St :=
  runW [(o, .trapdoor .north false false false)] (do rb (P (-1) 0 0); if off then air (P (-1) 0 0)) 0

/-- 35. An iron trapdoor opens when powered and closes when unpowered, at once. -/
theorem f35_trapdoor :
    at' (wE35 false) 0 0 0 = .trapdoor .north false true true ∧
    at' (wE35 true) 0 0 0 = .trapdoor .north false false false := by decide +kernel

/-! ## F. Slime and honey -/

def wF36a (k : Nat) : St :=
  runW [(o, .piston false .east false), (P 1 0 0, .slime), (P 1 1 0, .sandstone), (P 1 0 1, .glass)] (rb (P (-1) 0 0)) k
def wF36b (k : Nat) : St :=
  runW [(o, .piston false .east false), (P 1 0 0, .sandstone), (P 1 1 0, .slime)] (rb (P (-1) 0 0)) k

/-- 36. (corrected statement) A pushed slime block drags its pushable neighbours; a pushed non-sticky block
    does NOT drag a slime block beside it (only sticky blocks of the structure branch). -/
theorem f36_slime_drag :
    at' (wF36a 3) 2 0 0 = .slime ∧ at' (wF36a 3) 2 1 0 = .sandstone ∧ at' (wF36a 3) 2 0 1 = .glass ∧
    at' (wF36a 3) 1 1 0 = .air ∧ ok (wF36a 3) ∧
    at' (wF36b 3) 2 0 0 = .sandstone ∧ at' (wF36b 3) 1 1 0 = .slime ∧ ok (wF36b 3) := by decide +kernel

/-- 37 (G). Slime and honey do not stick to each other. -/
theorem f37_no_stick : canStick .slime .honey = false ∧ canStick .honey .slime = false := ⟨rfl, rfl⟩

def wF38a (k : Nat) : St := runW [(o, .piston false .east false), (P 1 0 0, .terracotta .north)] (rb (P (-1) 0 0)) k
def wF38b (k : Nat) : St :=
  runW [(o, .piston true .east true), (P 1 0 0, .head true .east false), (P 2 0 0, .terracotta .north)] (bump F o) k
def wF38c (k : Nat) : St :=
  runW [(o, .piston false .east false), (P 1 0 0, .slime), (P 1 1 0, .terracotta .north)] (rb (P (-1) 0 0)) k

/-- 38. Glazed terracotta is pushed, but not pulled by a sticky piston and not dragged by slime. -/
theorem f38_terracotta :
    at' (wF38a 3) 2 0 0 = .terracotta .north ∧ ok (wF38a 3) ∧
    at' (wF38b 3) 0 0 0 = .piston true .east false ∧ at' (wF38b 3) 1 0 0 = .air ∧
    at' (wF38b 3) 2 0 0 = .terracotta .north ∧ ok (wF38b 3) ∧
    at' (wF38c 3) 2 0 0 = .slime ∧ at' (wF38c 3) 1 1 0 = .terracotta .north ∧ ok (wF38c 3) := by decide +kernel

/-- n slime blocks in a row (x = 1..n), each with sandstone on its 4 sides -/
def slimeRow (n : Nat) : List (Pos × BS) :=
  (List.range n).flatMap fun (i : Nat) => let x : Int := i + 1
    [(P x 0 0, .slime), (P x 1 0, .sandstone), (P x (-1) 0, .sandstone), (P x 0 1, .sandstone), (P x 0 (-1), .sandstone)]
def wF39 (n k : Nat) : St := runW ((o, .piston false .east false) :: slimeRow n) (rb (P (-1) 0 0)) k

/-- 39. The 12-block limit counts the whole slime structure: 2 slimes + 8 attached blocks (10) move,
    3 slimes + 12 attached (15) do not. -/
theorem f39_slime_limit :
    at' (wF39 2 3) 3 0 0 = .slime ∧ at' (wF39 2 3) 3 1 0 = .sandstone ∧ at' (wF39 2 3) 1 1 0 = .air ∧ ok (wF39 2 3) ∧
    (wF39 3 0).events = [] ∧ at' (wF39 3 3) 0 0 0 = .piston false .east false ∧ ok (wF39 3 3) := by decide +kernel

def wF40 (k : Nat) : St :=
  runW [(o, .piston true .east true), (P 1 0 0, .head true .east false), (P 2 0 0, .slime), (P 2 1 0, .sandstone)]
    (bump F o) k

/-- 40. A sticky piston pulling a slime block pulls the attached structure. -/
theorem f40_pull_structure :
    at' (wF40 3) 1 0 0 = .slime ∧ at' (wF40 3) 1 1 0 = .sandstone ∧ at' (wF40 3) 2 0 0 = .air ∧
    at' (wF40 3) 2 1 0 = .air ∧ ok (wF40 3) := by decide +kernel

/-- slime at x=1; an extended piston (powered by a redstone block) beside the slime (side=true) or in front of
    a sandstone glued on top of the slime (side=false). -/
def wF41 (side : Bool) (k : Nat) : St :=
  runW (if side then
      [(o, .piston false .east false), (P 1 0 0, .slime), (P 1 1 0, .piston false .up true), (P 1 2 0, .head false .up false),
       (P 0 1 0, .redstoneBlock)]
    else
      [(o, .piston false .east false), (P 1 0 0, .slime), (P 1 1 0, .sandstone), (P 2 1 0, .piston false .up true),
       (P 2 2 0, .head false .up false), (P 3 1 0, .redstoneBlock), (P (-1) 0 0, .redstoneBlock)])
    (bump F o) k

/-- 41. (corrected statement) An immovable block BESIDE a slime structure is simply left behind; an immovable
    block IN FRONT of any block of the structure makes the whole push fail. -/
theorem f41_immovable :
    at' (wF41 true 3) 2 0 0 = .slime ∧ at' (wF41 true 3) 1 1 0 = .piston false .up true ∧ ok (wF41 true 3) ∧
    (wF41 false 0).events = [] ∧ at' (wF41 false 3) 0 0 0 = .piston false .east false ∧
    at' (wF41 false 3) 1 0 0 = .slime ∧ ok (wF41 false 3) := by decide +kernel

/-! ## G. Flying machines and global properties -/

/-- The classic two-sticky-piston slime/observer flying machine (testing/cases/10gt_e), started by firing
    the observer at (3,0,0). -/
def fm : List (Pos × BS) :=
  [(P 1 0 0, .piston true .east false), (P 2 0 0, .slime), (P 3 0 0, .observer .east false),
   (P 0 0 1, .observer .west false), (P 1 0 1, .slime), (P 2 0 1, .piston true .west false)]
def wFM (v : Pos) (k : Nat) : St :=
  runW (fm.map fun (p, b) => (p.shift ⟨v.x, v.y, v.z⟩, b)) (scheduleTick (P (3 + v.x) v.y v.z) .observer 2) k

/-- 42. The flying machine moves 1 block west every 10 gt (box check around the machine, two periods).
    Each period contains exactly one 0-tick placement: the west sticky piston retracts while the slime it pushed
    is still moving, so the slime is placed by `finalTickPlace` (at tick 4, cell (0,0,1)). Hence this machine is
    NOT in the scope of the no-0-tick theorem `speed_bound`. -/
theorem f42_flying_machine :
    boxShift (wFM o 1) (wFM o 11) (P (-1) 0 0) (rng (-4) 6) (rng (-1) 1) (rng (-1) 2) ∧
    boxShift (wFM o 11) (wFM o 21) (P (-1) 0 0) (rng (-5) 5) (rng (-1) 1) (rng (-1) 2) ∧
    zeroTicks (wFM o 3) = 0 ∧ zeroTicks (wFM o 4) = 1 ∧ zeroTicks (wFM o 11) = 1 ∧
    zeroTicks (wFM o 21) = 2 ∧ ok (wFM o 21) := by decide +kernel

/-- 43. A world with pistons, slime, lamps, note blocks and trapdoors but no redstone block and no observer:
    updating every block does nothing. (The general (G) statement is not proved: see report.) -/
def w43 : List (Pos × BS) :=
  [(o, .piston false .east false), (P 1 0 0, .slime), (P 0 1 0, .lamp false), (P 0 0 1, .noteBlock .harp 0 false),
   (P (-1) 0 0, .trapdoor .north false false false), (P 2 0 0, .piston true .up false)]
def wG43 (k : Nat) : St := runW w43 (w43.forM (fun (p, _) => bump F p)) k
theorem f43_no_source :
    w43.all (fun (p, b) => (wG43 6).world p == b) ∧ (wG43 0).events = [] ∧ (wG43 0).ticks = [] ∧ ok (wG43 6) := by
  decide +kernel

theorem serverTick_split (n : Nat) (s : St) :
    ((serverTick n).run s).2 = Speed.ph3 n (Speed.mid (Speed.ph2 n (Speed.ph1 n (Speed.pre s)))) := rfl

/-- 44 (G, slime part). No slime or honey is ever created: a state with none (in the world and in every block
    entity) has none after a game tick. -/
theorem f44_no_slime_created (n : Nat) (s : St) (h : Speed.QS s) : Speed.QS ((serverTick n).run s).2 := by
  rw [serverTick_split]
  exact Speed.slime_ph3 n _ (Speed.slime_ph2 n _ (Speed.slime_ph1 n _ h))

/-- 45. Translation: the flying machine started at offset (5,7,-3) behaves exactly shifted (two periods). -/
theorem f45_translation :
    (List.range 22).all (fun t =>
      boxShift (wFM o t) (wFM (P 5 7 (-3)) t) (P 5 7 (-3)) (rng (-5) 6) (rng (-1) 1) (rng (-1) 2)) := by
  decide +kernel

/-- HashMap iteration order of three cells in a row starting at `v`, as offsets from `v`. -/
def ord46 (v : Pos) : Option (List Pos) :=
  (hmIterOrder ((List.range 3).map (fun (i : Nat) => (P (v.x + i) v.y v.z, ()))) []).map
    (·.map fun e => P (e.1.x - v.x) (e.1.y - v.y) (e.1.z - v.z))

/-- 46. The vacate order of the same 3-block line depends on its absolute position. -/
theorem f46_hash_order :
    ord46 o = some [P 0 0 0, P 1 0 0, P 2 0 0] ∧ ord46 (P 14 0 0) = some [P 2 0 0, P 0 0 0, P 1 0 0] := by
  decide +kernel

/-- 47. The 1-gt pulse of fact 8 is a 0-tick: the spat block is placed by `finalTickPlace`. -/
theorem f47_zero_tick : zeroTicks (wRet true 1 4) = 1 ∧ zeroTicks (wRet true 4 4) = 0 := by decide +kernel

def wG48 (k : Nat) : St :=
  runW [(P (-1) 0 0, .piston false .east false), (P 1 0 0, .piston false .west false)]
    (do rb (P (-2) 0 0); rb (P 2 0 0)) k

/-- 48. Two pistons extending into the same cell in the same tick: the first queued event wins, the second
    piston stays retracted. -/
theorem f48_same_cell :
    (wG48 0).events.map (·.pos) = [P (-1) 0 0, P 1 0 0] ∧
    at' (wG48 1) (-1) 0 0 = .piston false .east true ∧ at' (wG48 1) 1 0 0 = .piston false .west false ∧
    at' (wG48 3) 0 0 0 = .head false .east false ∧ at' (wG48 3) 1 0 0 = .piston false .west false ∧ ok (wG48 3) := by
  decide +kernel

/-- 49. No valid flying machine beats 80/13 b/s (`speed_bound`): a faster period is impossible. -/
theorem f49_no_fast (s : St) (T : Nat) (v : Vec) (hfast : 4 * T < 13 * v.norm1) : ¬ Speed.ValidFMI Speed.Inv'' s T v :=
  fun h => by have := Speed.speed_bound s T v h; omega

/-- 50. Recorded game cases (testing/cases), started as the test bench does (observer fired = tick scheduled in 2 gt);
    the model state equals the in-game end schematic on a box around the machine. -/
def case1 : List (Pos × BS) :=
  [(o, .observer .north false), (P 0 0 1, .redstoneBlock), (P 0 0 2, .piston false .east false), (P 1 0 2, .sandstone)]
def case1end : List (Pos × BS) :=
  [(o, .observer .north false), (P 0 0 1, .redstoneBlock), (P 0 0 2, .piston false .east true),
   (P 1 0 2, .head false .east false), (P 2 0 2, .sandstone)]
def case5 : List (Pos × BS) :=
  (o, .observer .north false) :: (P 0 0 1, .piston false .east false) ::
    (List.range 12).map (fun (i : Nat) => (P ((i : Int) + 1) 0 1, .sandstone))
def case5end : List (Pos × BS) :=
  (o, .observer .north false) :: (P 0 0 1, .piston false .east false) ::
    (List.range 12).map (fun (i : Nat) => (P ((i : Int) + 2) 0 1, .sandstone))
def catStart : List (Pos × BS) :=
  [(o, .piston false .east false), (P 2 0 0, .slime), (P 3 0 0, .piston true .west false),
   (P 2 0 1, .observer .west false), (P 2 1 0, .redstoneBlock)]
def catEnd : List (Pos × BS) :=
  [(o, .piston false .east false), (P 1 0 0, .slime), (P 2 0 0, .head true .west false),
   (P 3 0 0, .piston true .west true), (P 1 0 1, .observer .west false), (P 1 1 0, .redstoneBlock)]
def runCase (l : List (Pos × BS)) (ob : Pos) (k : Nat) : St := runW l (scheduleTick ob .observer 2) k
def boxEq (s : St) (l : List (Pos × BS)) (xs ys zs : List Int) : Bool := boxShift (St.ofList l) s o xs ys zs

theorem f50_game_cases :
    boxEq (runCase case1 o 4) case1end (rng (-1) 3) (rng (-1) 1) (rng (-1) 3) ∧ ok (runCase case1 o 4) ∧
    boxEq (runCase case5 o 6) case5end (rng (-1) 14) (rng (-1) 1) (rng (-1) 2) ∧ ok (runCase case5 o 6) ∧
    boxEq (runCase catStart (P 2 0 1) 4) catEnd (rng (-1) 4) (rng (-1) 2) (rng (-1) 2) ∧
    ok (runCase catStart (P 2 0 1) 4) := by decide +kernel

end UM.Facts

#print axioms UM.Facts.f04_unpushable
#print axioms UM.Facts.f44_no_slime_created
#print axioms UM.Facts.f49_no_fast
#print axioms UM.Facts.f50_game_cases
