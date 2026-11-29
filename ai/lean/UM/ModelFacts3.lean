/-
  UM.ModelFacts3 : round 3 of model facts (MODEL_FACTS3.md), aimed at future proofs. Numbers h01..h50 follow the file.
-/
import UM.ModelFacts2
import UM.Speed.SlimeFreeFinal

namespace UM.Facts3
open UM UM.Facts UM.Facts2 UM.Speed

set_option maxRecDepth 200000

/-! ## A. Power locality -/

/-- position of p relative to c -/
def off (c p : Pos) : Pos := ⟨p.x - c.x, p.y - c.y, p.z - c.z⟩

theorem off_of_rel (p : Pos) (d : Dir) : off (p.rel d) p = o.rel d.opp := by
  cases d <;> simp [off, Pos.rel, Dir.step, Dir.opp, o, P] <;> omega

theorem off_of_uprel (p : Pos) (d : Dir) : off ((p.up).rel d) p = (o.rel d.opp).rel .down := by
  cases d <;> simp [off, Pos.up, Pos.rel, Dir.step, Dir.opp, o, P] <;> omega

/-- A cell is an *emitter* if it gives a nonzero (weak) signal in some direction. -/
def Emits (b : BS) : Prop := ∃ e, b.signal e ≠ 0

theorem fold_zero (l : List Dir) (g : Dir → Nat) (hg : ∀ d, g d = 0) :
    l.foldl (fun acc d => max acc (g d)) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.foldl, hg x, ih]

/-- If no cell gives strong power, `hasSignal q e` holds only at an emitter q. -/
theorem hasSignal_weak (s : St) (q : Pos) (e : Dir) (hns : ∀ r e', (s.get r).directSignal e' = 0)
    (h : s.hasSignal q e = true) : (s.get q).signal e ≠ 0 := by
  have hz : s.directSignalTo q = 0 := fold_zero _ _ (fun d => hns _ d)
  simp only [St.hasSignal, St.signalAt, hz, decide_eq_true_eq] at h
  split at h <;> omega

/-- The 11 offsets of the redstone-block cone: 6 neighbours, 2 below, below + 4 horizontals. -/
def rsOff : List Pos :=
  [P 0 (-1) 0, P 0 1 0, P 0 0 (-1), P 0 0 1, P (-1) 0 0, P 1 0 0,
   P 0 (-2) 0, P 0 (-1) (-1), P 0 (-1) 1, P (-1) (-1) 0, P 1 (-1) 0]

theorem rsOff_card : rsOff.length = 11 ∧ rsOff.Nodup := by decide

/-- h01 (G). Redstone cone: if the only emitter is a redstone block at c (no strong power anywhere: no powered
    observer), every powered piston p ≠ c lies in the 11-cell cone of c. -/
theorem h01_rs_cone (s : St) (c p : Pos) (f : Dir) (hns : ∀ r e, (s.get r).directSignal e = 0)
    (hone : ∀ r, r ≠ c → ∀ e, (s.get r).signal e = 0) (hpc : p ≠ c) (h : s.pistonSignal p f = true) :
    off c p ∈ rsOff := by
  have at_c : ∀ q e, s.hasSignal q e = true → q = c := fun q e hq => by
    exact Classical.byContradiction fun hne => hasSignal_weak s q e hns hq (hone q hne e)
  simp only [St.pistonSignal, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with (⟨d, -, -, hd⟩ | hd) | ⟨d, -, hdd, hd⟩
  · have := at_c _ _ hd; subst this; rw [off_of_rel]; cases d <;> decide
  · exact absurd (at_c _ _ hd) hpc
  · have := at_c _ _ hd; subst this; rw [off_of_uprel]
    cases d <;> first | decide | exact absurd hdd (by decide)

/-- h03 (G). Power radius: a powered piston has an emitter (a redstone block or a powered observer) within
    L1 distance 3. -/
theorem h03_radius (s : St) (p : Pos) (f : Dir) (h : s.pistonSignal p f = true) :
    ∃ e, dist1 p e ≤ 3 ∧ (s.get e = .redstoneBlock ∨ ∃ g, s.get e = .observer g true) := by
  have emit : ∀ (b : BS) (e : Dir), b.signal e ≠ 0 → b = .redstoneBlock ∨ ∃ g, b = .observer g true := by
    intro b e hb; cases b <;> simp [BS.signal] at hb ⊢
    rename_i g pw; cases pw <;> simp at hb ⊢
  have semit : ∀ (b : BS) (e : Dir), b.directSignal e ≠ 0 → ∃ g, b = .observer g true := by
    intro b e hb; exact ⟨e, g30_strong_power b e hb⟩
  -- one hasSignal: an emitter at q, or a powered observer next to q
  have one : ∀ q e, s.hasSignal q e = true → ∃ r, dist1 q r ≤ 1 ∧
      (s.get r = .redstoneBlock ∨ ∃ g, s.get r = .observer g true) := by
    intro q e hq
    by_cases hs : (s.get q).signal e = 0
    · -- strong power through the conductor q
      have hd : s.directSignalTo q ≠ 0 := by
        simp only [St.hasSignal, St.signalAt, hs, Nat.zero_max, decide_eq_true_eq] at hq
        split at hq <;> omega
      have : ∃ e', (s.get (q.rel e')).directSignal e' ≠ 0 := by
        exact Classical.byContradiction fun hn => hd (fold_zero _ _ (fun e' => Classical.byContradiction fun h' => hn ⟨e', h'⟩))
      obtain ⟨e', he'⟩ := this
      exact ⟨q.rel e', by have := dist_rel q q e'; rw [dist_self] at this; omega, Or.inr (semit _ _ he')⟩
    · exact ⟨q, by simp [dist_self], emit _ _ hs⟩
  have d1 : ∀ d, dist1 p (p.rel d) ≤ 1 := fun d => by have := dist_rel p p d; rw [dist_self] at this; omega
  have d2 : ∀ d, dist1 p ((p.up).rel d) ≤ 2 := fun d => by
    have := dist_rel p p.up d; have := dist_rel p p .up; rw [dist_self] at this; unfold Pos.up at *; omega
  simp only [St.pistonSignal, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with (⟨d, -, -, hd⟩ | hd) | ⟨d, -, -, hd⟩
  · obtain ⟨r, hr, hr'⟩ := one _ _ hd; exact ⟨r, by have := dist_tri p (p.rel d) r; have := d1 d; omega, hr'⟩
  · obtain ⟨r, hr, hr'⟩ := one _ _ hd; exact ⟨r, by omega, hr'⟩
  · obtain ⟨r, hr, hr'⟩ := one _ _ hd; exact ⟨r, by have := dist_tri p ((p.up).rel d) r; have := d2 d; omega, hr'⟩


theorem rel_opp_back (q : Pos) (f : Dir) : (q.rel f).rel f.opp = q := by
  cases q; cases f <;> simp [Pos.rel, Dir.step, Dir.opp] <;> omega

theorem off_self (p : Pos) : off p p = o := by simp [off, o, P]

theorem off_up (p : Pos) : off p.up p = P 0 (-1) 0 := by simp [off, Pos.up, Pos.rel, Dir.step, P]; omega

/-- h02 (G). Observer cone: if the only emitter is a powered observer at c facing f, with output cell
    b = c - f, every powered piston p (not a conductor, p ≠ c) is b, b + down, or (only when b is a conductor) one
    of the 11 cells of the cone of b (rsOff around b), minus c: at most 10 cells. -/
theorem h02_obs_cone (s : St) (c p : Pos) (f g : Dir) (hc : s.get c = .observer f true)
    (hone : ∀ r, r ≠ c → ∀ e, (s.get r).signal e = 0 ∧ (s.get r).directSignal e = 0)
    (hpc : p ≠ c) (hpk : (s.get p).conductor = false) (h : s.pistonSignal p g = true) :
    off (c.rel f.opp) p = o ∨ off (c.rel f.opp) p = P 0 (-1) 0 ∨
      ((s.get (c.rel f.opp)).conductor = true ∧ off (c.rel f.opp) p ∈ rsOff) := by
  -- strong power only out of the observer's back
  have strong : ∀ q, s.directSignalTo q ≠ 0 → q = c.rel f.opp := by
    intro q hq
    have : ∃ e', (s.get (q.rel e')).directSignal e' ≠ 0 :=
      Classical.byContradiction fun hn => hq (fold_zero _ _ (fun e' => Classical.byContradiction fun h' => hn ⟨e', h'⟩))
    obtain ⟨e', he'⟩ := this
    have hqc : q.rel e' = c := Classical.byContradiction fun hne => he' (hone _ hne e').2
    rw [hqc, hc] at he'
    have : f = e' := by simp [BS.directSignal] at he'; exact he'
    subst this; rw [← hqc, rel_opp_back]
  have one : ∀ q e, s.hasSignal q e = true → (q = c ∧ e = f) ∨ (q = c.rel f.opp ∧ (s.get q).conductor = true) := by
    intro q e hq
    by_cases hqc : q = c
    · by_cases hef : e = f
      · exact Or.inl ⟨hqc, hef⟩
      · exfalso; subst hqc
        simp only [St.hasSignal, St.signalAt, hc, BS.conductor, BS.signal, decide_eq_true_eq] at hq
        simp [Ne.symm hef] at hq
    · have h0 := (hone q hqc e).1
      simp only [St.hasSignal, St.signalAt, h0, Nat.zero_max, decide_eq_true_eq] at hq
      split at hq
      · exact Or.inr ⟨strong q (by omega), by assumption⟩
      · omega
  simp only [St.pistonSignal, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with (⟨d, -, -, hd⟩ | hd) | ⟨d, -, hdd, hd⟩
  · rcases one _ _ hd with ⟨h1, rfl⟩ | ⟨h1, h2⟩
    · left; rw [← h1, rel_opp_back, off_self]
    · right; right; refine ⟨h1 ▸ h2, ?_⟩; rw [← h1, off_of_rel]; cases d <;> decide
  · rcases one _ _ hd with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact absurd h1 hpc
    · exfalso; rw [hpk] at h2; simp at h2
  · rcases one _ _ hd with ⟨h1, rfl⟩ | ⟨h1, h2⟩
    · right; left; rw [← h1, rel_opp_back, off_up]
    · right; right; refine ⟨h1 ▸ h2, ?_⟩; rw [← h1, off_of_uprel]
      cases d <;> first | decide | exact absurd hdd (by decide)


/-! ## h07. L lower bounds: one source switching on, pistons extended at the same time (testing/tools/lnumbers_results.txt) -/

def lw0 : List (Pos × BS) := [(P (-1) (-1) (0), .piston false .west false) , (P (-1) (0) (0), .piston false .north false) , (P (0) (-2) (0), .piston false .south false) , (P (0) (-1) (0), .piston false .north false) , (P (0) (-1) (1), .piston false .west false) , (P (0) (0) (-1), .piston false .north false) , (P (0) (0) (1), .piston false .west false) , (P (0) (1) (0), .piston false .north false) , (P (1) (-1) (0), .piston false .down false) , (P (1) (0) (0), .piston false .south false)]
def lp0 : List Pos := [P (-1) (-1) (0), P (-1) (0) (0), P (0) (-2) (0), P (0) (-1) (0), P (0) (-1) (1), P (0) (0) (-1), P (0) (0) (1), P (0) (1) (0), P (1) (-1) (0), P (1) (0) (0)]
def lw1 : List (Pos × BS) := [(P (-1) (-1) (0), .piston false .west false) , (P (-1) (0) (0), .piston false .west false) , (P (0) (-2) (0), .piston false .west false) , (P (0) (-1) (-1), .piston false .west false) , (P (0) (-1) (0), .piston false .east false) , (P (0) (-1) (1), .piston false .west false) , (P (0) (0) (-1), .piston false .west false) , (P (0) (0) (1), .piston false .west false) , (P (0) (1) (0), .piston false .west false) , (P (1) (0) (0), .piston false .east false)]
def lp1 : List Pos := [P (-1) (-1) (0), P (-1) (0) (0), P (0) (-2) (0), P (0) (-1) (-1), P (0) (-1) (0), P (0) (-1) (1), P (0) (0) (-1), P (0) (0) (1), P (0) (1) (0), P (1) (0) (0)]
def lw2 : List (Pos × BS) := [(P (0) (-2) (0), .piston false .east false) , (P (0) (-1) (-1), .piston false .east false) , (P (0) (-1) (0), .piston false .east false) , (P (0) (-1) (1), .piston false .east false) , (P (0) (0) (-1), .piston false .east false) , (P (0) (0) (1), .piston false .east false) , (P (0) (1) (0), .piston false .east false) , (P (1) (0) (0), .piston false .east false)]
def lp2 : List Pos := [P (0) (-2) (0), P (0) (-1) (-1), P (0) (-1) (0), P (0) (-1) (1), P (0) (0) (-1), P (0) (0) (1), P (0) (1) (0), P (1) (0) (0)]
def lw3 : List (Pos × BS) := [(P (-1) (0) (0), .piston false .down false) , (P (-1) (1) (0), .piston false .north false) , (P (0) (0) (-1), .piston false .west false) , (P (0) (0) (1), .piston false .east false) , (P (0) (1) (-1), .piston false .north false) , (P (0) (1) (1), .piston false .west false) , (P (0) (2) (0), .piston false .east false) , (P (1) (0) (0), .piston false .down false) , (P (1) (1) (0), .piston false .south false), (o, .observer .down false), (P (0) (1) (0), .sandstone)]
def lp3 : List Pos := [P (-1) (0) (0), P (-1) (1) (0), P (0) (0) (-1), P (0) (0) (1), P (0) (1) (-1), P (0) (1) (1), P (0) (2) (0), P (1) (0) (0), P (1) (1) (0)]
def lw4 : List (Pos × BS) := [(P (-1) (0) (0), .piston false .west false) , (P (-1) (1) (0), .piston false .west false) , (P (0) (0) (-1), .piston false .east false) , (P (0) (0) (1), .piston false .west false) , (P (0) (1) (-1), .piston false .east false) , (P (0) (1) (1), .piston false .west false) , (P (0) (2) (0), .piston false .east false) , (P (1) (0) (0), .piston false .east false) , (P (1) (1) (0), .piston false .east false), (o, .observer .down false), (P (0) (1) (0), .sandstone)]
def lp4 : List Pos := [P (-1) (0) (0), P (-1) (1) (0), P (0) (0) (-1), P (0) (0) (1), P (0) (1) (-1), P (0) (1) (1), P (0) (2) (0), P (1) (0) (0), P (1) (1) (0)]
def lw17 : List (Pos × BS) := [(P (1) (-2) (0), .piston false .east false) , (P (1) (-1) (-1), .piston false .east false) , (P (1) (-1) (0), .piston false .east false) , (P (1) (-1) (1), .piston false .east false) , (P (1) (0) (-1), .piston false .east false) , (P (1) (0) (1), .piston false .east false) , (P (1) (1) (0), .piston false .east false) , (P (2) (0) (0), .piston false .east false), (o, .observer .west false), (P (1) (0) (0), .sandstone)]
def lp17 : List Pos := [P (1) (-2) (0), P (1) (-1) (-1), P (1) (-1) (0), P (1) (-1) (1), P (1) (0) (-1), P (1) (0) (1), P (1) (1) (0), P (2) (0) (0)]
def nExt (s : St) (ps : List Pos) : Nat := (ps.filter fun p => match s.world p with | .piston _ _ true => true | _ => false).length

/-- h07 (C). L lower bounds: redstone block 10 / 10 / 8 (all facings / W,E / E only), observer (glass placed in front,
    sandstone behind) 9 / 9 / 8. All pistons of each witness are extended at the same tick (no oos). -/
theorem h07_L_witnesses :
    nExt (runW lw0 (rb o) 1) lp0 = 10 ∧ ok (runW lw0 (rb o) 1) ∧
    nExt (runW lw1 (rb o) 1) lp1 = 10 ∧ ok (runW lw1 (rb o) 1) ∧
    nExt (runW lw2 (rb o) 1) lp2 = 8 ∧ ok (runW lw2 (rb o) 1) ∧
    nExt (runW lw3 (poke F (P (0) (-1) (0)) .glass) 2) lp3 = 9 ∧ ok (runW lw3 (poke F (P (0) (-1) (0)) .glass) 2) ∧
    nExt (runW lw4 (poke F (P (0) (-1) (0)) .glass) 2) lp4 = 9 ∧ ok (runW lw4 (poke F (P (0) (-1) (0)) .glass) 2) ∧
    nExt (runW lw17 (poke F (P (-1) (0) (0)) .glass) 2) lp17 = 8 ∧ ok (runW lw17 (poke F (P (-1) (0) (0)) .glass) 2) := by
  decide +kernel

/-! ## h05. The cones are tight; the piston below a redstone block cannot have a free head -/

def faceAway (v : Pos) : Dir :=
  if v.y = -1 ∧ v.x = 0 ∧ v.z = 0 then .down else if v.y = 1 then .up else if v.z = -1 then .north
  else if v.z = 1 then .south else if v.x = -1 ∧ v.y = 0 then .west else .east
def coneWorld (b : Pos) (extra : List (Pos × BS)) (skip : Pos) : List (Pos × BS) :=
  extra ++ ((rsOff.filter (· != skip)).map fun v => (P (b.x + v.x) (b.y + v.y) (b.z + v.z), .piston false (faceAway v) false))
def allPowered (s : St) (b : Pos) (skip : Pos) : Bool :=
  (rsOff.filter (· != skip)).all fun v => s.pistonSignal (P (b.x + v.x) (b.y + v.y) (b.z + v.z)) (faceAway v)

/-- h05a (C). All 11 cells of the redstone cone can hold powered pistons at once; for an observer (facing east,
    sandstone output cell b = (-1,0,0)) all 10 cells of its cone can. So the cone bounds of h01 / h02 are tight. -/
theorem h05_cones_tight :
    allPowered (St.ofList (coneWorld o [(o, .redstoneBlock)] (P 9 9 9))) o (P 9 9 9) = true ∧
    allPowered (St.ofList (coneWorld (P (-1) 0 0) [(o, .observer .east true), (P (-1) 0 0, .sandstone)] (P 1 0 0)))
      (P (-1) 0 0) (P 1 0 0) = true := by decide +kernel

/-- h05b (G). Every neighbour of c + down is c or a cell of the redstone cone of c: if all 11 cone cells hold
    pistons, the one at c + down has no free front cell, so at most 10 of them can extend (K_rs = 10 with heads). -/
theorem h05_below_blocked (c : Pos) (g : Dir) : (c.rel .down).rel g = c ∨ off c ((c.rel .down).rel g) ∈ rsOff := by
  cases c; cases g <;> simp [off, Pos.rel, Dir.step, rsOff, P] <;> omega

/-! ## h11. Vacated cells = rows (checked worlds) -/

def vac (s : St) : Nat := (s.log.filter fun c => match c with | .write _ _ _ .vacate => true | _ => false).length

/-- h11 (C). Cells vacated by one event: an extension vacates rows(S) − 1, a pull rows(S).
    2 slimes + 8 attached (5 rows) → 4; a 5-block line (1 row) → 0; slime + 2 attached (3 rows) → 2;
    1-block sticky pull (1 row) → 1; slime + 1 attached pulled (2 rows) → 2. -/
theorem h11_vacated_rows :
    vac (wF39 2 1) = 4 ∧ vac (wA3 5 1) = 0 ∧ vac (wF36a 1) = 2 ∧ vac (wRet true 4 1) - vac (wRet true 4 0) = 1 ∧
    vac (wF40 1) = 2 := by decide +kernel

/-! ## h23 / h24. Pull start and rows -/

/-- h23 (G). A pull never moves the piston or its (air) arm cell. -/
theorem h23_arm_not_pulled (s : St) (p : Pos) (d : Dir) (r : RSt) (harm : s.get (p.rel d) = .air)
    (h : resolve s p d false = some (true, r)) : p ∉ r.toPush ∧ p.rel d ∉ r.toPush := by
  obtain ⟨-, -, -, h4, -⟩ := resolve_facts s p d false r h
  refine ⟨fun hm => (h4 p hm).2 rfl, fun hm => ?_⟩
  have := (h4 _ hm).1; rw [harm] at this; simp [Pushed] at this

/-- h24 (G). Two pushed cells on different rows force a slime or honey block in the world: a slime-free push
    is one row (round-2 fact 1). -/
theorem h24_rows_need_slime (s : St) (p : Pos) (d : Dir) (r : RSt) (h : resolve s p d true = some (true, r))
    (x y : Pos) (hx : x ∈ r.toPush) (hy : y ∈ r.toPush) (hxy : ¬ sameRow d x y) :
    ∃ q, s.world q = .slime ∨ s.world q = .honey := by
  refine Classical.byContradiction fun hn => ?_
  have hsf : SlimeFree s := fun q => ⟨fun e => hn ⟨q, Or.inl e⟩, fun e => hn ⟨q, Or.inr e⟩⟩
  obtain ⟨k, -, hr, -⟩ := g01_ray s p d r hsf h
  rw [hr] at hx hy
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
  apply hxy
  have := Rear.sameRow_rel (d := d) (e := d) rfl p ((i : Int) + 1)
  have := Rear.sameRow_rel (d := d) (e := d) rfl p ((j : Int) + 1)
  exact Rear.sameRow_trans (Rear.sameRow_symm ‹sameRow d p (p.rel d ((i : Int) + 1))›) this

/-! ## h41. Inert toggles -/

/-- Signal congruence: two worlds whose cells agree on signal, strong signal and conductor status everywhere
    have the same `signalAt`, `pistonSignal` and `hasNeighborSignal`. -/
theorem signal_congr (s s' : St) (hsg : ∀ r e, (s.get r).signal e = (s'.get r).signal e)
    (hds : ∀ r e, (s.get r).directSignal e = (s'.get r).directSignal e)
    (hco : ∀ r, (s.get r).conductor = (s'.get r).conductor) :
    (∀ q e, s.signalAt q e = s'.signalAt q e) ∧ (∀ p f, s.pistonSignal p f = s'.pistonSignal p f) ∧
    (∀ p, s.hasNeighborSignal p = s'.hasNeighborSignal p) := by
  have h1 : ∀ q e, s.signalAt q e = s'.signalAt q e := fun q e => by
    simp only [St.signalAt, St.directSignalTo, Dir.values, List.foldl, hsg, hds, hco]
  have h2 : ∀ q e, s.hasSignal q e = s'.hasSignal q e := fun q e => by simp only [St.hasSignal, h1]
  exact ⟨h1, fun p f => by simp only [St.pistonSignal, h2], fun p => by simp only [St.hasNeighborSignal, h2]⟩

/-- h41 (G). Lamp `lit`, note-block instrument / note / `powered`, trapdoor `open` / `powered` / half / facing never
    change a signal: replacing such a block by another state of the same kind changes no `signalAt`,
    `pistonSignal` or `hasNeighborSignal` anywhere. -/
theorem h41_inert_toggle (s : St) (q : Pos) (b : BS)
    (hk : (∃ l l', s.get q = .lamp l ∧ b = .lamp l') ∨
          (∃ i n w i' n' w', s.get q = .noteBlock i n w ∧ b = .noteBlock i' n' w') ∨
          (∃ f t o w f' t' o' w', s.get q = .trapdoor f t o w ∧ b = .trapdoor f' t' o' w')) :
    let s' : St := { s with world := updFun s.world q b }
    (∀ r e, s.signalAt r e = s'.signalAt r e) ∧ (∀ p f, s.pistonSignal p f = s'.pistonSignal p f) ∧
    (∀ p, s.hasNeighborSignal p = s'.hasNeighborSignal p) := by
  intro s'
  have hg : ∀ r, s'.get r = if r = q then b else s.get r := fun r => rfl
  have key : ∀ r, (∀ e, (s.get r).signal e = (s'.get r).signal e) ∧ (∀ e, (s.get r).directSignal e = (s'.get r).directSignal e) ∧
      (s.get r).conductor = (s'.get r).conductor := fun r => by
    rw [hg]; by_cases hr : r = q
    · subst hr; rw [if_pos rfl]
      rcases hk with ⟨l, l', h1, rfl⟩ | ⟨i, n, w, i', n', w', h1, rfl⟩ | ⟨f, t, o, w, f', t', o', w', h1, rfl⟩ <;>
        rw [h1] <;> exact ⟨fun _ => rfl, fun _ => rfl, rfl⟩
    · rw [if_neg hr]; exact ⟨fun _ => rfl, fun _ => rfl, rfl⟩
  exact signal_congr s s' (fun r e => (key r).1 e) (fun r e => (key r).2.1 e) (fun r => (key r).2.2)

/-! ## h46. The slime-free bound needs slime-freeness only at the start -/

theorem qs_step {s m : St} (h : QS s) (hs : StepNZT s m) : QS m := by
  obtain ⟨⟨-, n, rfl, -⟩, -⟩ := hs
  exact f44_no_slime_created n s h

/-- ReachAx without the per-tick slime hypotheses. -/
def ReachAx' (ax : Axis) : Nat → St → St → Prop
  | 0, s, s' => s' = s
  | k+1, s, s' => ∃ m, StepNZT s m ∧ AxisStep ax s m ∧ ReachAx' ax k m s'

theorem reachAx_of (ax : Axis) : ∀ T s s', QS s → ReachAx' ax T s s' → ReachAx ax T s s' := by
  intro T; induction T with
  | zero => intro s s' _ h; exact h
  | succ T ih =>
    intro s s' hq ⟨m, hs, ha, hr⟩
    have hm := qs_step hq hs
    exact ⟨m, hs, ha, qs_view hm, hm.2, ih m s' hm hr⟩

def ValidAx' (s : St) (T : Nat) (v : Vec) (d : Dir) : Prop :=
  WFI Inv3' s ∧ 0 < T ∧ (∃ L : List Pos, ∀ p, s.world p ≠ .air → p ∈ L) ∧ (∃ p, s.view.real p = true) ∧
  SlimeFreeS s ∧ SlimeFreeBE s ∧ (∃ k : Nat, v = ⟨k * d.step.1, k * d.step.2.1, k * d.step.2.2⟩) ∧
  ∃ s', ReachAx' d.axis T s s' ∧ Obs.Eq s'.obs (s.obs.shift v)

/-- h46 (G). `slimeFreeBound` with slime-freeness assumed only for the start state (the per-tick SlimeFreeS /
    SlimeFreeBE hypotheses of ReachAx follow from it by `slime_ph1/2/3`). -/
theorem h46_slimeFreeBound' (s : St) (T : Nat) (v : Vec) (d : Dir) (h : ValidAx' s T v d) (L : List Pos)
    (hL : L.Nodup) (hLc : ∀ p, s.world p ≠ .air → p ∈ L) :
    v.norm1 * (13 * cnt L s.view + 11 * rearCnt L s.view d) ≤ 4 * cnt L s.view * T := by
  obtain ⟨hw, hT, hfin, hreal, hsf, hbe, hk, s', hr, hobs⟩ := h
  exact slimeFreeBound s T v d ⟨hw, hT, hfin, hreal, hsf, hbe, hk, s', reachAx_of _ T s s' (qs_of_view hsf hbe) hr, hobs⟩ L hL hLc

/-- h47 (G). The R1 dichotomy: a start state is slime-free (h46 applies), or some cell holds slime or honey, or
    some block entity carries one (then the machine contains a non-piston block: `powerBoundNP` applies). -/
theorem h47_dichotomy (s : St) :
    (SlimeFreeS s ∧ SlimeFreeBE s) ∨ ¬ SlimeFreeS s ∨ ¬ SlimeFreeBE s := by
  by_cases h1 : SlimeFreeS s
  · by_cases h2 : SlimeFreeBE s
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr h2)
  · exact Or.inr (Or.inl h1)

/-! ## h48. Translation at an offset where the HashMap buckets differ -/

/-- h48 (C). The flying machine of round-1 fact 42 started at offset (2^16 + 1, 0, 0) behaves exactly shifted over
    two periods, although HashMap buckets differ at that offset (round-2 fact 40). -/
theorem h48_translation_far :
    (List.range 22).all (fun t =>
      boxShift (wFM o t) (wFM (P 65537 0 0) t) (P 65537 0 0) (rng (-5) 6) (rng (-1) 1) (rng (-1) 2)) := by
  decide +kernel


/-! ## h12. HashMap irrelevance for slime-free extensions -/

/-- If every key is removed afterwards, the HashMap iteration visits nothing. -/
theorem hm_all_removed {β} (entries : List (Pos × β)) (removed : List Pos)
    (h : ∀ e ∈ entries, e.1 ∈ removed) : hmIterOrder entries removed = none ∨ hmIterOrder entries removed = some [] := by
  unfold hmIterOrder
  split
  · exact Or.inl rfl
  · right
    have hn : ∀ x ∈ entries.zip (List.range entries.length), x.1.1 ∈ removed := fun x hx => h x.1 (List.of_mem_zip hx).1
    have : (entries.zip (List.range entries.length)).filter (fun e => !decide (e.1.1 ∈ removed)) = [] :=
      List.filter_eq_nil_iff.2 (fun x hx => by simp [hn x hx])
    simp [this, sortByKey]

/-- In a ray, every cell is the destination of the previous cell or the arm cell p + d. -/
theorem ray_covered (p : Pos) (d : Dir) (k : Nat) :
    ∀ x ∈ rayP p d k, x ∈ (rayP p d k).map (fun q => q.rel d) ++ [p.rel d] := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  simp at hi
  cases i with
  | zero => simp
  | succ j =>
    apply List.mem_append_left
    refine List.mem_map.2 ⟨p.rel d ((j : Int) + 1), List.mem_map.2 ⟨j, List.mem_range.2 (by omega), rfl⟩, ?_⟩
    rw [show (1 : Int) = 1 from rfl, rel_relP]; push_cast; rfl

/-- h12 (G, HashMap level). A slime-free extension vacates no cell: the vacate loop of `moveBlocks` (iteration over
    the entries that are not destinations or the arm) is empty, whatever the HashMap order. -/
theorem h12_slimefree_no_vacate (s : St) (p : Pos) (d : Dir) (r : RSt) (hsf : SlimeFree s)
    (h : resolve s p d true = some (true, r)) (shapes : List BS) :
    hmIterOrder (r.toPush.zip shapes) (r.toPush.map (fun q => q.rel d) ++ [p.rel d]) = none ∨
    hmIterOrder (r.toPush.zip shapes) (r.toPush.map (fun q => q.rel d) ++ [p.rel d]) = some [] := by
  obtain ⟨k, -, hr, -⟩ := g01_ray s p d r hsf h
  apply hm_all_removed
  intro e he
  rw [hr] at he ⊢
  exact ray_covered p d k e.1 (List.of_mem_zip he).1


/-! ## h34 / h35. Empty update stack, empty event queue -/

/-- h34 (G). When `runUpdates` finishes in scope, the neighbour-update stack is empty and the counter is 0
    (already proved as `ru_idle`, InvPres.lean). -/
theorem h34_updates_clean (n : Nat) (s : St) (h : ((runUpdates n).run s).2.oos = none) : idle ((runUpdates n).run s).2 :=
  ru_idle n s h

/-- h35 (G). When the block-event phase finishes in scope, the event queue is empty. -/
theorem h35_events_clean : ∀ (n : Nat) (s : St), ((runBlockEvents n).run s).2.oos = none →
    ((runBlockEvents n).run s).2.events = [] := by
  intro n; induction n with
  | zero =>
    intro s h; exfalso; rw [runBlockEvents.eq_1] at h
    have : ((setOos "fuel").run s).2.oos.isSome = true := by
      unfold setOos; show (if (s.oos.isNone) = true then _ else s).oos.isSome = true
      split
      · simp
      · rename_i hh; cases hh2 : s.oos <;> simp_all
    rw [h] at this; simp at this
  | succ k ih =>
    intro s h
    have hg : (get : M St).run s = (s, s) := rfl
    rw [runBlockEvents.eq_2, bind_run, hg] at h ⊢
    cases he : s.events with
    | nil => simp only [he] at h ⊢; exact he
    | cons e rest =>
      simp only [he, bind_run] at h ⊢
      generalize hs1 : ((modify fun s : St => { s with events := rest } : M Unit).run s).2 = s1 at h ⊢
      have hgs : (getS e.pos).run s1 = (s1.get e.pos, s1) := rfl
      simp only [hgs, bind_run] at h ⊢
      split at h <;> (rename_i hc; simp only [hc, if_true, if_false, Bool.false_eq_true, bind_run] at h ⊢) <;>
        exact ih _ h

end UM.Facts3

#print axioms UM.Facts3.h01_rs_cone
#print axioms UM.Facts3.h02_obs_cone
#print axioms UM.Facts3.h03_radius
#print axioms UM.Facts3.h05_cones_tight
#print axioms UM.Facts3.h05_below_blocked
#print axioms UM.Facts3.h07_L_witnesses
#print axioms UM.Facts3.h11_vacated_rows
#print axioms UM.Facts3.h12_slimefree_no_vacate
#print axioms UM.Facts3.h23_arm_not_pulled
#print axioms UM.Facts3.h24_rows_need_slime
#print axioms UM.Facts3.h34_updates_clean
#print axioms UM.Facts3.h35_events_clean
#print axioms UM.Facts3.h41_inert_toggle
#print axioms UM.Facts3.h46_slimeFreeBound'
#print axioms UM.Facts3.h47_dichotomy
#print axioms UM.Facts3.h48_translation_far
