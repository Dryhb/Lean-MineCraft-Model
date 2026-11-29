/-
  UM.ModelFacts2 : round 2 of model validation (MODEL_FACTS2.md, items 1-50): geometry, locality, power,
  symmetry, engine sanity. Item numbers g01..g50 follow MODEL_FACTS2.md. Concrete facts are kernel-checked runs.
-/
import UM.ModelFacts
import UM.Speed.P2RPush

namespace UM.Facts2
open UM UM.Facts UM.Speed

set_option maxRecDepth 200000

/-! ## A. Geometry of one push / pull -/

/-- A1 (G). Slime-free push = a ray p+d .. p+kd, k ≤ 12, followed by air. -/
theorem g01_ray (s : St) (p : Pos) (d : Dir) (r : RSt) (hsf : SlimeFree s)
    (h : resolve s p d true = some (true, r)) :
    ∃ k : Nat, k ≤ 12 ∧ r.toPush = rayP p d k ∧ (0 < k → s.get (p.rel d ((k : Int) + 1)) = .air) := by
  obtain ⟨k, hk, hr⟩ := pushRayP s p d r hsf h
  refine ⟨k, hk, hr, fun hk0 => ?_⟩
  have hlast : p.rel d ((k - 1 : Nat) + 1 : Int) ∈ r.toPush := by
    rw [hr]; exact List.mem_map.2 ⟨k - 1, List.mem_range.2 (by omega), rfl⟩
  have e1 : ((k - 1 : Nat) : Int) + 1 = (k : Int) := by omega
  rw [e1] at hlast
  rcases (resolve_facts s p d true r h).2.2.2.2.2 _ hlast with hm | ha
  · exfalso
    simp only [ite_true, rel_relP] at hm
    rw [hr] at hm
    obtain ⟨i, hi, he⟩ := List.mem_map.1 hm
    have := rel_injP _ _ _ _ he
    simp at hi; omega
  · simpa [rel_relP] using ha

/-- A2 (G, slime allowed). The block behind a pushing piston is never pushed (it would have to move into the
    piston). Only hypothesis: the piston cell is not air. -/
theorem g02_behind (s : St) (p : Pos) (d : Dir) (r : RSt) (hp : s.get p ≠ .air)
    (h : resolve s p d true = some (true, r)) : p.rel d (-1) ∉ r.toPush := by
  intro hm
  obtain ⟨-, -, -, h4, -, h6⟩ := resolve_facts s p d true r h
  have e : (p.rel d (-1)).rel d = p := by rw [show (1 : Int) = 1 from rfl, rel_relP]; simpa using rel_zero p d
  rcases h6 _ hm with h' | h' <;> simp only [ite_true, e] at h'
  · exact (h4 p h').2 rfl
  · exact hp h'

/-- A4 (G). No overwrite: each destination is the source of another moved block, or air. -/
theorem g04_no_overwrite (s : St) (p : Pos) (d : Dir) (e : Bool) (r : RSt) (h : resolve s p d e = some (true, r)) :
    ∀ x ∈ r.toPush, x.rel (if e then d else d.opp) ∈ r.toPush ∨ s.get (x.rel (if e then d else d.opp)) = .air :=
  (resolve_facts s p d e r h).2.2.2.2.2

/-- A6 (G). Slime-free pull moves at most the block at p+2d. -/
theorem g06_pull_one : PullOne := pullOne

/-- A9 (G). An immovable front (extended piston, head or moving block): the resolver refuses, and the extension
    attempt (`moveBlocks`) returns false without touching the state. -/
theorem g09_resolve (s : St) (p : Pos) (d : Dir)
    (h : (∃ sk f, s.get (p.rel d) = .piston sk f true) ∨ (∃ sk f sh, s.get (p.rel d) = .head sk f sh) ∨
         (∃ sk f, s.get (p.rel d) = .moving sk f)) :
    resolve s p d true = some (false, {}) := by
  rcases h with ⟨sk, f, h⟩ | ⟨sk, f, sh, h⟩ | ⟨sk, f, h⟩ <;>
    simp [resolve, h, St.isPushable, BS.isAir, BS.unbreakable, BS.pushReaction]

theorem g09_moveBlocks (n : Nat) (s : St) (p : Pos) (d : Dir) (sk : Bool)
    (h : resolve s p d true = some (false, {})) : (moveBlocks (n + 1) p d sk true).run s = (false, s) := by
  rw [moveBlocks.eq_2]
  simp [h, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, StateT.run]

/-- A10 (G). The piston is never among the moved blocks of its own event. -/
theorem g10_base_fixed (s : St) (p : Pos) (d : Dir) (e : Bool) (r : RSt) (h : resolve s p d e = some (true, r)) :
    p ∉ r.toPush := fun hm => ((resolve_facts s p d e r h).2.2.2.1 p hm).2 rfl


/-! ## B. Locality -/

/-- B14 (definition level). The neighbour-update order and the shape-update order each list every direction
    exactly once, so one `setBlock` with flags 3 sends exactly one neighbour and one shape update per side. -/
theorem g14_orders : updateOrder.Perm Dir.values ∧ shapeOrder.Perm Dir.values := by decide

/-- L1 distance. -/
def dist1 (p q : Pos) : Nat := (p.x - q.x).natAbs + (p.y - q.y).natAbs + (p.z - q.z).natAbs

theorem dist_rel (p q : Pos) (d : Dir) : dist1 p (q.rel d) ≤ dist1 p q + 1 := by
  cases d <;> simp [dist1, Pos.rel, Dir.step] <;> omega

theorem dist_self (p : Pos) : dist1 p p = 0 := by simp [dist1]

/-- Signal congruence: `hasSignal q d` only reads q and the strong output of its 6 neighbours. -/
theorem hasSignal_congr (s s' : St) (q : Pos) (d : Dir) (hq : s.get q = s'.get q)
    (hn : ∀ e, (s.get (q.rel e)).directSignal e = (s'.get (q.rel e)).directSignal e) :
    s.hasSignal q d = s'.hasSignal q d := by
  simp only [St.hasSignal, St.signalAt, St.directSignalTo, Dir.values, List.foldl, hq, hn]

theorem hasSignal_near (s s' : St) (q : Pos) (d : Dir) (h : ∀ r, dist1 q r ≤ 1 → s.get r = s'.get r) :
    s.hasSignal q d = s'.hasSignal q d :=
  hasSignal_congr s s' q d (h q (by simp [dist_self])) (fun e => by
    rw [h (q.rel e) (by have := dist_rel q q e; rw [dist_self] at this; omega)])

theorem dist_tri (p q r : Pos) : dist1 p r ≤ dist1 p q + dist1 q r := by simp [dist1]; omega

/-- B17 (G). Quasi-connectivity cone: `pistonSignal p` depends only on the cells within L1 distance 3 of p. -/
theorem g17_qc_cone (s s' : St) (p : Pos) (f : Dir) (h : ∀ r, dist1 p r ≤ 3 → s.get r = s'.get r) :
    s.pistonSignal p f = s'.pistonSignal p f := by
  have hnear : ∀ q, dist1 p q ≤ 2 → ∀ d, s.hasSignal q d = s'.hasSignal q d := fun q hq d =>
    hasSignal_near s s' q d (fun r hr => h r (by have := dist_tri p q r; omega))
  have d1 : ∀ d, dist1 p (p.rel d) ≤ 2 := fun d => by have := dist_rel p p d; rw [dist_self] at this; omega
  have d2 : ∀ d, dist1 p ((p.up).rel d) ≤ 2 := fun d => by
    have := dist_rel p p.up d; have := dist_rel p p .up; rw [dist_self] at this; unfold Pos.up at *; omega
  have h1 : ∀ d, s.hasSignal (p.rel d) d = s'.hasSignal (p.rel d) d := fun d => hnear _ (d1 d) d
  have h2 : ∀ d, s.hasSignal ((p.up).rel d) d = s'.hasSignal ((p.up).rel d) d := fun d => hnear _ (d2 d) d
  have h3 : s.hasSignal p .down = s'.hasSignal p .down := hnear p (by simp [dist_self]) .down
  simp only [St.pistonSignal, h1, h2, h3]

/-- B18 (G). An observer's shape update schedules a tick only when it comes from the watched (front) side. -/
theorem g18_observer_front (s : St) (f d : Dir) (pw : Bool) (p np : Pos) (ns : BS) (hd : d ≠ f) :
    ((updateShape (.observer f pw) p d np ns).run s) = (.observer f pw, s) := by
  have hb : (f == d) = false := by revert hd; cases f <;> cases d <;> decide
  cases pw <;>
  simp [updateShape, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, StateT.run, hb]

/-! ## D. Power -/

theorem sig_vals (b : BS) (d : Dir) : (b.signal d = 0 ∨ b.signal d = 15) ∧ (b.directSignal d = 0 ∨ b.directSignal d = 15) := by
  cases b
  case observer f pw => cases pw <;> simp [BS.signal, BS.directSignal] <;> by_cases h : f = d <;> simp [h]
  all_goals simp [BS.signal, BS.directSignal]

theorem fold_vals (l : List Dir) (g : Dir → Nat) (hg : ∀ d, g d = 0 ∨ g d = 15) :
    ∀ a, (a = 0 ∨ a = 15) → (l.foldl (fun acc d => max acc (g d)) a = 0 ∨ l.foldl (fun acc d => max acc (g d)) a = 15) := by
  induction l with
  | nil => intro a ha; simpa using ha
  | cons x xs ih => intro a ha; apply ih; rcases ha with rfl | rfl <;> rcases hg x with h | h <;> simp [h]

/-- D29 (G). Every signal is 0 or 15 (no signal strength in this block set). -/
theorem g29_signal_0_15 (s : St) (q : Pos) (d : Dir) : s.signalAt q d = 0 ∨ s.signalAt q d = 15 := by
  have hd : s.directSignalTo q = 0 ∨ s.directSignalTo q = 15 :=
    fold_vals _ _ (fun e => (sig_vals _ e).2) 0 (Or.inl rfl)
  unfold St.signalAt
  dsimp only
  split
  · rcases (sig_vals (s.get q) d).1 with h | h <;> rcases hd with h' | h' <;> simp [h, h']
  · exact (sig_vals (s.get q) d).1

/-- D30 (G). Strong power only comes from a powered observer, out of its back face. -/
theorem g30_strong_power (b : BS) (d : Dir) (h : b.directSignal d ≠ 0) : b = .observer d true := by
  cases b <;> simp [BS.directSignal] at h
  rename_i f pw; cases pw <;> simp at h; subst h; rfl

/-- D31 (FALSE as stated). Replacing a powered observer by a redstone block can unpower a piston: the observer
    strongly powered the sandstone next to the piston, the redstone block does not. -/
def w31 (src : BS) : St := St.ofList [(o, .piston false .east false), (P (-1) 0 0, .sandstone), (P (-2) 0 0, src)]
theorem g31_not_monotone :
    (w31 (.observer .west true)).pistonSignal o .east = true ∧ (w31 .redstoneBlock).pistonSignal o .east = false := by
  decide +kernel

theorem rel_ne_rel (p : Pos) (d f : Dir) (h : d ≠ f) : p.rel d ≠ p.rel f := by
  cases d <;> cases f <;> simp_all [Pos.rel, Dir.step] <;> omega

/-- D32 (G form of round-1 fact 9). Changing only the cell in front of a piston, between two states that give
    no strong power (anything but a powered observer), does not change whether the piston is powered. -/
theorem g32_front_irrelevant (s s' : St) (p : Pos) (f : Dir)
    (hag : ∀ r, r ≠ p.rel f → s.get r = s'.get r)
    (h0 : ∀ e, (s.get (p.rel f)).directSignal e = 0) (h0' : ∀ e, (s'.get (p.rel f)).directSignal e = 0) :
    s.pistonSignal p f = s'.pistonSignal p f := by
  have hn : ∀ (q : Pos) (e : Dir), (s.get (q.rel e)).directSignal e = (s'.get (q.rel e)).directSignal e := fun q e => by
    by_cases hc : q.rel e = p.rel f
    · rw [hc, h0, h0']
    · rw [hag _ hc]
  have hs : ∀ (q : Pos) (d : Dir), q ≠ p.rel f → s.hasSignal q d = s'.hasSignal q d := fun q d hq =>
    hasSignal_congr s s' q d (hag q hq) (hn q)
  have h1 : ∀ d, (d != f && s.hasSignal (p.rel d) d) = (d != f && s'.hasSignal (p.rel d) d) := fun d => by
    by_cases hd : d = f
    · subst hd; cases d <;> rfl
    · rw [hs _ _ (rel_ne_rel p d f hd)]
  have h2 : ∀ d, s.hasSignal ((p.up).rel d) d = s'.hasSignal ((p.up).rel d) d := fun d =>
    hs _ _ (by cases d <;> cases f <;> simp [Pos.up, Pos.rel, Dir.step] <;> omega)
  have h3 : s.hasSignal p .down = s'.hasSignal p .down := hs _ _ (rel_ne_self p f 1 (by decide)).symm
  simp only [St.pistonSignal, h1, h2, h3]

/-! ## F. Engine sanity -/

/-- F42 (G). Block-event dedupe: queuing an event already in the queue changes nothing (except the ghost log). -/
theorem g42_dedupe (s : St) (e : BEvent) (h : e ∈ s.events) : (((blockEvent e).run s).2).events = s.events := by
  simp [blockEvent, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.run, h]
  rfl

/-! ## E. Symmetry -/

theorem shift_shift (v w : Vec) (p : Pos) : (p.shift w).shift v = p.shift (Myren.V3.add v w) := by
  simp [Pos.shift, Myren.V3.add]; omega

theorem unshift_unshift (v w : Vec) (p : Pos) : (p.unshift v).unshift w = p.unshift (Myren.V3.add v w) := by
  simp [Pos.unshift, Myren.V3.add]; omega

/-- E46 (G). `Obs.shift` composes: shifting by w then by v is shifting by v + w. -/
theorem g46_shift_comp (v w : Vec) (o : Obs) : Obs.Eq (Obs.shift v (Obs.shift w o)) (Obs.shift (Myren.V3.add v w) o) := by
  refine ⟨fun p => ?_, ?_, ?_, ?_, fun p => ?_, fun p => ?_, rfl, rfl⟩
  · simp [Obs.shift, unshift_unshift]
  · simp [Obs.shift, List.map_map, Function.comp_def, shift_shift]
  · simp [Obs.shift, List.map_map, Function.comp_def, shift_shift]
  · simp only [Obs.shift, List.map_map, Function.comp_def]
    congr 1; funext x; cases x with
    | mk b pend => cases b <;> simp [ObsBE.shift, shift_shift]
  · simp [Obs.shift, unshift_unshift]
  · simp only [Obs.shift, unshift_unshift]; cases o.beAt _ <;> simp [ObsBE.shift, shift_shift]

theorem g46_shift_zero (o : Obs) : Obs.Eq (Obs.shift Myren.V3.zero o) o := by
  have h0 : ∀ p : Pos, p.shift Myren.V3.zero = p := fun p => by simp [Pos.shift, Myren.V3.zero]
  have h1 : ∀ p : Pos, p.unshift Myren.V3.zero = p := fun p => by simp [Pos.unshift, Myren.V3.zero]
  refine ⟨fun p => by simp [Obs.shift, h1], ?_, ?_, ?_, fun p => by simp [Obs.shift, h1], fun p => ?_, rfl, rfl⟩
  · simp [Obs.shift, h0]
  · simp [Obs.shift, h0]
  · simp only [Obs.shift]
    conv => rhs; rw [← List.map_id o.tickerBEs]
    congr 1; funext x; cases x with
    | mk b pend => cases b <;> simp [ObsBE.shift, h0]
  · simp only [Obs.shift, h1]; cases o.beAt p <;> simp [ObsBE.shift, h0]


/-! ## C. Conservation and counts -/

/-- C21. Block entities created: a push of k blocks creates k+1 (k blocks + head); a retraction creates 1
    (the base), or 2 if a sticky piston pulls a block. (Heap sizes after the events; the earlier extension of
    `wRet` made 2.) -/
theorem g21_be_counts :
    (wA2 1).bes.size = 2 ∧ (wA3 3 1).bes.size = 4 ∧ (wA3 12 1).bes.size = 13 ∧
    (wRet false 4 1).bes.size = 2 + 1 ∧ (wRet true 4 1).bes.size = 2 + 2 := by decide +kernel

/-- C22 (G). A moving block entity with progress < 2 only advances: one tick raises progress by 1 (and sets
    progressO to the old progress) and changes no cell. So it lands on its third tick (progress 0, 1, 2). -/
theorem g22_beTick_advance (n : Nat) (s : St) (id : Nat) (hid : id < s.bes.size) (h : s.bes[id]!.progress < 2) :
    (((beTick (n + 1) id).run s).2).world = s.world ∧
    (((beTick (n + 1) id).run s).2).bes[id]!.progress = s.bes[id]!.progress + 1 ∧
    (((beTick (n + 1) id).run s).2).bes[id]!.progressO = s.bes[id]!.progress := by
  rw [beTick.eq_2]
  have h1 : ¬ (2 ≤ s.bes[id].progress) := by simp [getElem!_pos, hid] at h; omega
  simp [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, StateT.run, beSet, beOf,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, Array.getElem_modify, getElem!_pos, hid, h1]
  omega

/-- 0-tick chain world: sticky piston A (o, east) with block X at (1,0,0), powered by a redstone block R at
    (-1,0,0); piston C pushes R away; piston D (2,0,-1, south) is powered by its own redstone block but has had no
    update yet. The events of A (extend) and C (extend) are queued at the start (as if both were updated in the
    previous tick). -/
def w24 : List (Pos × BS) :=
  [(o, .piston true .east false), (P 1 0 0, .sandstone), (P (-1) 0 0, .redstoneBlock),
   (P (-1) 0 (-1), .piston false .south false), (P (-1) 0 (-2), .redstoneBlock),
   (P 2 0 (-1), .piston false .south false), (P 2 0 (-2), .redstoneBlock)]
def wC24 (k : Nat) : St :=
  runW w24 (do blockEvent ⟨o, .stickyPiston, 0, Dir.east.data3d⟩; blockEvent ⟨P (-1) 0 (-1), .piston, 0, Dir.south.data3d⟩) k

/-- C24 + F43. With a 0-tick a block moves twice in one tick: in tick 1, A pushes X east; C pushes R away, so A
    is unpowered and its retraction event runs in the same tick (0-tick: X is placed at (2,0,0) at once); the
    placement updates D, whose event also runs in that tick and pushes X south. Three chained events in one tick. -/
theorem g24_double_move :
    at' (wC24 1) 1 0 0 = .air ∧ at' (wC24 1) 2 0 0 = .moving false .south ∧ (wC24 1).events = [] ∧
    zeroTicks (wC24 1) = 1 ∧ at' (wC24 3) 2 0 1 = .sandstone ∧ ok (wC24 3) := by decide +kernel

def wC25 (k : Nat) : St :=
  runW [(o, .piston false .east false), (P 1 0 0, .observer .south false), (P 1 1 0, .slime)] (rb (P (-1) 0 0)) k

/-- C25. Moved blocks keep their facing (an observer pushed east keeps facing south; round-1 facts 28 and 38a
    show the same for an observer facing north and for glazed terracotta). -/
theorem g25_facing : at' (wC25 3) 2 0 0 = .observer .south false ∧ ok (wC25 3) := by decide +kernel

def wC26a (k : Nat) : St := runW [(o, .piston false .east false), (P 1 0 0, .lamp true)] (rb (P (-1) 0 0)) k
def wC26b (k : Nat) : St := runW [(o, .piston false .east false), (P 1 0 0, .observer .south true)] (rb (P (-1) 0 0)) k

/-- C26. A moved lit (unpowered) lamp lands lit and turns off 4 gt after landing. A moved powered observer
    (no pending tick) is reset to unpowered as it lands (`onPlace`) and does not fire. -/
theorem g26_state_kept :
    at' (wC26a 3) 2 0 0 = .lamp true ∧ at' (wC26a 6) 2 0 0 = .lamp true ∧ at' (wC26a 7) 2 0 0 = .lamp false ∧
    ok (wC26a 7) ∧
    at' (wC26b 3) 2 0 0 = .observer .south false ∧ (wC26b 5).ticks = [] ∧ ok (wC26b 5) := by decide +kernel

/-! ## E. Symmetry (concrete) -/

/-- Mirror-symmetric world (under x ↦ -x): two pistons facing each other across X = (0,0,1), both QC-powered by
    the redstone block above X; X holds glass, which is removed. -/
def w39 : List (Pos × BS) :=
  [(P (-1) 0 1, .piston false .east false), (P 1 0 1, .piston false .west false), (P 0 1 1, .redstoneBlock),
   (P 0 0 1, .glass)]
def wE39 (k : Nat) : St := runW w39 (air (P 0 0 1)) k

/-- E39. Mirror asymmetry: the world is its own mirror image, but the outcome is not (the west piston is updated
    first, W before E, so its event wins). -/
theorem g39_mirror :
    (wE39 0).events.map (·.pos) = [P (-1) 0 1, P 1 0 1] ∧
    at' (wE39 3) (-1) 0 1 = .piston false .east true ∧ at' (wE39 3) 0 0 1 = .head false .east false ∧
    at' (wE39 3) 1 0 1 = .piston false .west false ∧ ok (wE39 3) := by decide +kernel

/-- 210 sample cells around the origin. -/
def cells40 : List Pos := (List.range 210).map fun (i : Nat) =>
  P ((i : Int) % 7 - 3) ((i : Int) / 7 % 5 - 2) ((i : Int) / 35 - 3)

/-- E40 (corrected). The HashMap bucket (capacities 16, 32, 64) is NOT invariant under an x-shift by 2^16
    (the `h ^ (h >>> 16)` spreading mixes bits 16-21 in), but it is invariant under a shift by 2^22 on these
    samples. Hence the right period is 2^22 (general proof not done). -/
theorem g40_hash_period :
    cells40.any (fun p => [16, 32, 64].any fun c => bucket c p != bucket c (P (p.x + 65536) p.y p.z)) ∧
    cells40.all (fun p => [16, 32, 64].all fun c => bucket c p == bucket c (P (p.x + 4194304) p.y p.z)) := by
  decide +kernel

/-! ## F. Engine sanity (concrete) -/

def w44 : List (Pos × BS) := [(o, .observer .north false), (P 5 0 0, .observer .north false)]

/-- F44. Due ticks run in scheduling (sub-tick) order: the observer scheduled first fires first, so its own
    follow-up tick is queued first. -/
theorem g44_subtick_order :
    (runW w44 (do scheduleTick o .observer 2; scheduleTick (P 5 0 0) .observer 2) 2).ticks.map (·.pos) = [o, P 5 0 0] ∧
    (runW w44 (do scheduleTick (P 5 0 0) .observer 2; scheduleTick o .observer 2) 2).ticks.map (·.pos) = [P 5 0 0, o] := by
  decide +kernel


/-! ## E36. Translation invariance of the resolver -/

def shS (v : Vec) (s : St) : St := { s with world := fun q => s.world (q.unshift v) }
def shR (v : Vec) (r : RSt) : RSt := { toPush := r.toPush.map (Pos.shift v), toDestroy := r.toDestroy.map (Pos.shift v) }
def shC (v : Vec) (c : RCtx) : RCtx := { c with pistonPos := c.pistonPos.shift v }
@[simp] theorem shC_pd (v : Vec) (c : RCtx) : (shC v c).pushDir = c.pushDir := rfl
@[simp] theorem shC_pp (v : Vec) (c : RCtx) : (shC v c).pistonPos = c.pistonPos.shift v := rfl
@[simp] theorem shC_pdir (v : Vec) (c : RCtx) : (shC v c).pistonDir = c.pistonDir := rfl
def shO (v : Vec) : Option (Bool × RSt) → Option (Bool × RSt) := Option.map (fun x => (x.1, shR v x.2))

theorem sh_rel (v : Vec) (p : Pos) (d : Dir) (k : Int) : (p.shift v).rel d k = (p.rel d k).shift v := by
  cases d <;> simp [Pos.rel, Pos.shift, Dir.step] <;> omega
theorem sh_get (v : Vec) (s : St) (p : Pos) : (shS v s).get (p.shift v) = s.get p := by
  cases p; simp only [shS, St.get, Pos.shift, Pos.unshift]; congr 1 <;> simp
theorem sh_inj (v : Vec) (p q : Pos) : (p.shift v == q.shift v) = (p == q) := by
  have : p.shift v = q.shift v ↔ p = q := ⟨fun e => by
    cases p; cases q; simp [Pos.shift] at e ⊢; omega, fun e => by rw [e]⟩
  by_cases h : p = q
  · subst h; simp
  · have h2 : ¬ p.shift v = q.shift v := fun e => h (this.1 e)
    rw [beq_eq_false_iff_ne.2 h2, beq_eq_false_iff_ne.2 h]
theorem sh_push (v : Vec) (s : St) (st : BS) (p : Pos) (d : Dir) (a : Bool) (c : Dir) :
    (shS v s).isPushable st (p.shift v) d a c = s.isPushable st p d a c := rfl
theorem sh_contains (v : Vec) (l : List Pos) (p : Pos) : (l.map (Pos.shift v)).contains (p.shift v) = l.contains p := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.contains_cons, ih, sh_inj]
theorem sh_idx (v : Vec) (l : List Pos) (p : Pos) : idxOf (l.map (Pos.shift v)) (p.shift v) = idxOf l p := by
  unfold idxOf
  rw [List.findIdx?_map]; congr 1; funext x; exact sh_inj v x p
theorem sh_reorder (v : Vec) (l : List Pos) (a c : Nat) : reorder (l.map (Pos.shift v)) a c = (reorder l a c).map (Pos.shift v) := by
  simp [reorder, List.map_take, List.map_drop]

theorem sh_sticky (v : Vec) (s : St) (c : RCtx) (size : Nat) (start : Pos) :
    ∀ k ns bc, stickyChain (shS v s) (shC v c) size (start.shift v) k ns bc = stickyChain s c size start k ns bc := by
  intro k; induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro ns bc
    simp only [stickyChain, shC_pd, shC_pp, sh_rel, sh_get, sh_push, sh_inj, ih]


@[simp] theorem shR_push (v : Vec) (r : RSt) : (shR v r).toPush = r.toPush.map (Pos.shift v) := rfl
@[simp] theorem shR_destroy (v : Vec) (r : RSt) : (shR v r).toDestroy = r.toDestroy.map (Pos.shift v) := rfl
theorem shR_updP (v : Vec) (r : RSt) (l : List Pos) :
    { shR v r with toPush := l.map (Pos.shift v) } = shR v { r with toPush := l } := rfl
theorem shR_updD (v : Vec) (r : RSt) (l : List Pos) :
    { shR v r with toDestroy := l.map (Pos.shift v) } = shR v { r with toDestroy := l } := rfl
theorem shO_ite (v : Vec) (c : Prop) [Decidable c] (a b : Option (Bool × RSt)) :
    shO v (if c then a else b) = if c then shO v a else shO v b := by split <;> rfl
theorem shO_some (v : Vec) (b : Bool) (r : RSt) : shO v (some (b, r)) = some (b, shR v r) := rfl
theorem sh_added (v : Vec) (start : Pos) (d : Dir) (bc : Nat) :
    (List.range bc).reverse.map (fun (i : Nat) => (start.shift v).rel d (i : Int)) =
    ((List.range bc).reverse.map (fun (i : Nat) => start.rel d (i : Int))).map (Pos.shift v) := by
  simp [List.map_map, Function.comp_def, sh_rel]

theorem sh_all (v : Vec) (s : St) (c : RCtx) : ∀ n,
    (∀ r start dir, addBlockLine (shS v s) (shC v c) n (shR v r) (start.shift v) dir = shO v (addBlockLine s c n r start dir)) ∧
    (∀ r start ba i, forward (shS v s) (shC v c) n (shR v r) (start.shift v) ba i = shO v (forward s c n r start ba i)) ∧
    (∀ r j last, branchLoop (shS v s) (shC v c) n (shR v r) j last = shO v (branchLoop s c n r j last)) ∧
    (∀ r fp, addBranching (shS v s) (shC v c) n (shR v r) (fp.shift v) = shO v (addBranching s c n r fp)) ∧
    (∀ r fp fs ds, dirLoop (shS v s) (shC v c) n (shR v r) (fp.shift v) fs ds = shO v (dirLoop s c n r fp fs ds)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨iA, iF, iB, iR, iD⟩ := ih
    refine ⟨fun r start dir => ?_, fun r start ba i => ?_, fun r j last => ?_, fun r fp => ?_, fun r fp fs ds => ?_⟩
    · rw [addBlockLine.eq_2, addBlockLine.eq_2]
      simp only [sh_get, sh_push, sh_inj, shC_pp, shC_pd, shR_push, sh_contains, List.length_map, sh_sticky, shO_ite]
      repeat' (split <;> try simp only [*, ↓reduceIte, shO_some, Bool.false_eq_true] at *)
      all_goals first | rfl | simp only [sh_added, ← List.map_append, shR_updP, iF]
    · rw [forward.eq_2, forward.eq_2]
      simp only [shC_pd, sh_rel, shR_push, sh_idx]
      split
      · simp only [sh_reorder, shR_updP, iB]
      · simp only [sh_get, sh_push, sh_inj, shC_pp, List.length_map, shO_ite]
        repeat' (split <;> try simp only [*, ↓reduceIte, shO_some, Bool.false_eq_true] at *)
        all_goals first | rfl | (rw [← iF]; simp [shR]; done) | (simp [shO, shR]; done)
    · rw [branchLoop.eq_2, branchLoop.eq_2]
      split
      · rfl
      simp only [shR_push, List.getElem?_map]
      cases hj : r.toPush[j]? with
      | none => rfl
      | some bp =>
        simp only [Option.map_some, sh_get]
        split
        · rw [iR]
          cases hx : addBranching s c n r bp with
          | none => rfl
          | some x =>
            obtain ⟨b, r'⟩ := x
            cases b
            · rfl
            · simp only [shO_some, iB]
        · exact iB r (j + 1) last
    · rw [addBranching.eq_2, addBranching.eq_2, sh_get, iD]
    · cases ds with
      | nil => rw [dirLoop.eq_2, dirLoop.eq_2]; rfl
      | cons d ds =>
        rw [dirLoop.eq_3, dirLoop.eq_3]
        simp only [shC_pd, sh_rel, sh_get]
        split
        · split
          · rw [iA]
            cases hx : addBlockLine s c n r (fp.rel d) d with
            | none => rfl
            | some x =>
              obtain ⟨b, r'⟩ := x
              cases b
              · rfl
              · simp only [shO_some, iD]
          · exact iD r fp fs ds
        · exact iD r fp fs ds


theorem sh_loop (v : Vec) (s : St) (c : RCtx) :
    ∀ k r i, resolveLoop (shS v s) (shC v c) k (shR v r) i = shO v (resolveLoop s c k r i) := by
  intro k; induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro r i
    rw [resolveLoop.eq_2, resolveLoop.eq_2]
    simp only [shR_push, List.getElem?_map]
    cases hj : r.toPush[i]? with
    | none => rfl
    | some q =>
      simp only [Option.map_some, sh_get]
      split
      · rw [(sh_all v s c resolverFuel).2.2.2.1]
        cases hx : addBranching s c resolverFuel r q with
        | none => rfl
        | some x => obtain ⟨b, r'⟩ := x; cases b
                    · rfl
                    · simp only [shO_some, ih]
      · exact ih r (i + 1)

/-- E36 (G). Translation invariance of the piston structure resolver: resolving the shifted world at the
    shifted piston gives exactly the shifted result (same order, same success flag). -/
theorem g36_resolve_shift (v : Vec) (s : St) (p : Pos) (d : Dir) (e : Bool) :
    resolve (shS v s) (p.shift v) d e = shO v (resolve s p d e) := by
  have hc : RCtx.mk' (p.shift v) d e = shC v (RCtx.mk' p d e) := rfl
  have hs : (if e then (p.shift v).rel d else (p.shift v).rel d 2) = (if e then p.rel d else p.rel d 2).shift v := by
    cases e <;> simp [sh_rel]
  unfold resolve
  simp only [hc, hs]
  generalize (if e then p.rel d else p.rel d 2) = st
  simp only [sh_get, sh_push, shC_pd, shC_pdir]
  split
  · split <;> simp [shO, shR]
  · have hA : addBlockLine (shS v s) (shC v (RCtx.mk' p d e)) resolverFuel {} (st.shift v) (RCtx.mk' p d e).pushDir =
        shO v (addBlockLine s (RCtx.mk' p d e) resolverFuel {} st (RCtx.mk' p d e).pushDir) :=
      (sh_all v s (RCtx.mk' p d e) resolverFuel).1 {} st _
    rw [hA]
    cases hx : addBlockLine s (RCtx.mk' p d e) resolverFuel {} st (RCtx.mk' p d e).pushDir with
    | none => rfl
    | some x => obtain ⟨b, r'⟩ := x; cases b
                · rfl
                · simp only [shO_some, sh_loop]

end UM.Facts2

#print axioms UM.Facts2.g02_behind
#print axioms UM.Facts2.g17_qc_cone
#print axioms UM.Facts2.g22_beTick_advance
#print axioms UM.Facts2.g32_front_irrelevant
#print axioms UM.Facts2.g36_resolve_shift
#print axioms UM.Facts2.g46_shift_comp
#print axioms UM.Facts2.g24_double_move
