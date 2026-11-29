/-
  UM.PassLemma : LAYER B of UM.PassBound (research/idea3b/REPORT.md).
  Class: every block move is a +x step and every piston faces +x.

  `GeomTrace` = PistonTrace + the geometric/power axioms of a +x trace:
   * (stepX)    every block either stays or moves by +x in each tick (rows y,z are invariant);
   * (pushMove) a pushed block moves +x at the act's tick;
   * (inj)      one block per cell at each tick (with stepX this gives the row order invariant);
   * (F1)       the pusher does not move at the ticks time .. retr+2 (extended / retracting piston);
   * (disj)     two acts of the same pusher have disjoint [time, retr] intervals (re-extend only after retraction);
   * (F2)       every act except <= bnd boundary acts is attributed to a NON-PISTON `cutter a` that, at the cut tick
                `cutT a` (time <= cutT <= retr; < retr only through QC/BUD delay), sits at `pusher + offs a` with
                offs a in N0 (5 non-front faces of p + 5 faces of p+y other than p) and MOVES (+x) at that tick;
   * (F3)       non-piston moves >= 3 ticks apart: NOT a field, it follows from `busy` + `move` + `pushMove`.
  N0 minus the back face: `back_impossible` proves offset -x cannot occur (X would move into the standing pusher).
  The 9 remaining offsets lie in 7 rows (dy,dz): the triple row (1,0) (dx = -1,0,1) and 6 single rows.

  PER-ROW LEMMAS (targets `RowBoundSingle`, `RowBoundTriple`, NOT yet proved; numerically checked by
  research/idea3b/row_game.py, potential in research/idea3b/LEAN_STATUS.md):
      single row : 3 * cuts(X,row,N) + 3 * pushes(X,N) <= N + rowK C      (cuts <= slack/3 + O(C))
      triple row :     cuts(X,row,N) + 3 * pushes(X,N) <= N + rowK C      (cuts <= slack   + O(C))
  PROVED here: per-row lemmas  =>  pass inequality  =>  PassTrace  =>  59 |v| <= 18 T (via passBoundA).
-/
import UM.PassBoundProof
import UM.MyrenPowerLoss

namespace UM.Myren

def ex : V3 := ⟨1, 0, 0⟩

/-- N0 for a +x piston, as offsets (cutter - pusher). -/
def N0 : List V3 :=
  [⟨-1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, -1, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, -1⟩,
   ⟨0, 2, 0⟩, ⟨-1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨0, 1, 1⟩, ⟨0, 1, -1⟩]

def singleRows : List (Int × Int) := [(-1, 0), (0, 1), (0, -1), (2, 0), (1, 1), (1, -1)]
def tripleRow : Int × Int := (1, 0)
def rows7 : List (Int × Int) := tripleRow :: singleRows

structure GeomTrace extends PistonTrace where
  stepX : ∀ (b : Fin C) (t : Nat), pos b (t + 1) = pos b t ∨ pos b (t + 1) = (pos b t).add ex
  pushMove : ∀ a ∈ acts, ∀ b : Fin C, a.pushed.contains b = true → pos b (a.time + 1) = (pos b a.time).add ex
  inj : ∀ (t : Nat) (b b' : Fin C), pos b t = pos b' t → b = b'
  retr : Act C → Nat
  retr_ge : ∀ a ∈ acts, a.time ≤ retr a
  F1 : ∀ a ∈ acts, ∀ s, a.time ≤ s → s ≤ retr a + 2 → pos a.pusher (s + 1) = pos a.pusher s
  disj : acts.Pairwise (fun a a' => a.pusher = a'.pusher → retr a < a'.time ∨ retr a' < a.time)
  att : Act C → Bool
  bnd : Nat
  attBnd : (acts.filter (fun a => !att a)).length ≤ bnd
  cutter : Act C → Fin C
  offs : Act C → V3
  cutT : Act C → Nat
  F2 : ∀ a ∈ acts, att a = true →
    isPiston (cutter a) = false ∧ offs a ∈ N0 ∧ a.time ≤ cutT a ∧ cutT a ≤ retr a ∧
    pos (cutter a) (cutT a) = (pos a.pusher (cutT a)).add (offs a) ∧
    pos (cutter a) (cutT a + 1) = (pos (cutter a) (cutT a)).add ex

namespace GeomTrace

variable (T : GeomTrace)

abbrev AN (N : Nat) : List (Act T.C) := Apref T.toPushTrace N
/-- attributed acts before N -/
abbrev attA (N : Nat) : List (Act T.C) := (T.AN N).filter T.att
/-- attributed acts before N cut by X -/
abbrev cutA (X : Fin T.C) (N : Nat) : List (Act T.C) := (T.attA N).filter (fun a => decide (T.cutter a = X))
def rowOf (a : Act T.C) : Int × Int := ((T.offs a).y, (T.offs a).z)
/-- acts before N cut by X from the row (dy,dz) -/
def cuts (X : Fin T.C) (ρ : Int × Int) (N : Nat) : Nat :=
  ((T.cutA X N).filter (fun a => decide (T.rowOf a = ρ))).length
/-- pushes (= moves, by pushMove/move) of X at ticks < N -/
def pushes (X : Fin T.C) (N : Nat) : Nat := ((T.AN N).filter (fun a => a.pushed.contains X)).length

end GeomTrace

def rowK (C : Nat) : Nat := 9 * C + 9

/-- TARGET (per-offset pass lemma, single rows): cuts <= slack/3 + O(C), slack = N - 3 * pushes. -/
def RowBoundSingle : Prop :=
  ∀ (T : GeomTrace) (X : Fin T.C) (ρ : Int × Int) (N : Nat), T.isPiston X = false → ρ ∈ singleRows →
    3 * T.cuts X ρ N + 3 * T.pushes X N ≤ N + rowK T.C

/-- TARGET (triple row (dy,dz) = (1,0), offsets y-x, y, y+x): cuts <= slack + O(C). -/
def RowBoundTriple : Prop :=
  ∀ (T : GeomTrace) (X : Fin T.C) (N : Nat), T.isPiston X = false →
    T.cuts X tripleRow N + 3 * T.pushes X N ≤ N + rowK T.C

/-! ### The back face cannot be the cutter -/

theorem back_add (v : V3) : (v.add ⟨-1, 0, 0⟩).add ex = v := by
  cases v; simp [V3.add, ex]; omega

theorem back_impossible (T : GeomTrace) (a : Act T.C) (ha : a ∈ T.acts) (h : T.att a = true) :
    T.offs a ≠ ⟨-1, 0, 0⟩ := by
  intro ho
  obtain ⟨hnp, _, h1, h2, h3, h4⟩ := T.F2 a ha h
  have hs := T.F1 a ha (T.cutT a) h1 (by omega)
  have hpp := T.pusherPiston a ha
  rw [ho] at h3
  rw [h3, back_add, ← hs] at h4
  have := T.inj _ _ _ h4
  rw [this, hpp] at hnp
  exact Bool.noConfusion hnp

theorem row_mem (T : GeomTrace) (a : Act T.C) (ha : a ∈ T.acts) (h : T.att a = true) :
    T.rowOf a ∈ rows7 := by
  have hb := back_impossible T a ha h
  have hm := (T.F2 a ha h).2.1
  unfold GeomTrace.rowOf
  generalize T.offs a = o at hb hm
  simp only [N0, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hb | decide

/-! ### Counting -/

theorem nodup_rows7 : rows7.Nodup := by decide

abbrev NPL (Q : PistonTrace) : List (Fin Q.C) := (List.finRange Q.C).filter (fun b => !Q.isPiston b)

theorem NPL_len (Q : PistonTrace) : (NPL Q).length = Q.C - Q.nP := by
  have := len_split Q.isPiston (List.finRange Q.C)
  have h2 : Q.nP = ((List.finRange Q.C).filter Q.isPiston).length := rfl
  simp only [List.length_finRange] at this
  simp only [NPL]; omega

theorem snp_eq (Q : PistonTrace) (N : Nat) :
    Q.snp N = ((NPL Q).map (fun b => ((Apref Q.toPushTrace N).filter (fun a => a.pushed.contains b)).length)).sum := by
  rw [double_count_L (fun a b => a.pushed.contains b) (NPL Q) (Apref Q.toPushTrace N)]
  unfold PistonTrace.snp
  congr 1
  apply List.map_congr_left
  intro a ha
  have hnd := (Q.limit a (List.mem_filter.1 ha).1).2.1
  unfold NPL
  rw [List.countP_filter]
  have := count_filter_eq Q.C (fun b => (!Q.isPiston b) && a.pushed.contains b)
    (a.pushed.filter (fun b => !Q.isPiston b)) (List.Pairwise.filter _ hnd) (by intro b; simp [and_comm])
  simpa [Bool.and_comm] using this.symm

/-- per non-piston X: all its attributions + 9 * pushes <= 3 N + 3 rowK -/
theorem per_cutter (T : GeomTrace) (hS : RowBoundSingle) (hT : RowBoundTriple) (X : Fin T.C)
    (hX : T.isPiston X = false) (N : Nat) :
    (T.cutA X N).length + 9 * T.pushes X N ≤ 3 * N + 3 * rowK T.C := by
  have hf := fibre T.rowOf rows7 nodup_rows7 (T.cutA X N) (by
    intro a ha
    have h1 := List.mem_filter.1 ha
    have h2 := List.mem_filter.1 h1.1
    have h3 := List.mem_filter.1 h2.1
    exact row_mem T a h3.1 h2.2)
  have e : ∀ ρ, ((T.cutA X N).filter (fun a => decide (T.rowOf a = ρ))).length = T.cuts X ρ N := fun _ => rfl
  simp only [e, rows7, singleRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hf
  have t0 := hT T X N hX
  have s1 := hS T X (-1, 0) N hX (by decide)
  have s2 := hS T X (0, 1) N hX (by decide)
  have s3 := hS T X (0, -1) N hX (by decide)
  have s4 := hS T X (2, 0) N hX (by decide)
  have s5 := hS T X (1, 1) N hX (by decide)
  have s6 := hS T X (1, -1) N hX (by decide)
  omega

/-- The pass inequality of LAYER A, from the per-row lemmas. -/
theorem pass_of_rows (hS : RowBoundSingle) (hT : RowBoundTriple) (T : GeomTrace) (N : Nat) :
    T.toPistonTrace.nActs N + 9 * T.toPistonTrace.snp N
      ≤ 3 * (T.C - T.nP) * N + (T.bnd + 3 * (T.C - T.nP) * rowK T.C) := by
  -- split acts into unattributed and attributed
  have hsplit := len_split T.att (T.AN N)
  have hun : ((T.AN N).filter (fun a => !T.att a)).length ≤ T.bnd := by
    have hsub : ((T.AN N).filter (fun a => !T.att a)).Sublist (T.acts.filter (fun a => !T.att a)) :=
      List.filter_sublist.filter _
    exact Nat.le_trans hsub.length_le T.attBnd
  -- fibre of attributed acts over the cutter
  have hnd : (NPL T.toPistonTrace).Nodup := List.Pairwise.filter _ (List.nodup_finRange _)
  have hf := fibre T.cutter (NPL T.toPistonTrace) hnd (T.attA N) (by
    intro a ha
    have h1 := List.mem_filter.1 ha
    have h2 := List.mem_filter.1 h1.1
    have := (T.F2 a h2.1 h1.2).1
    simp [NPL, this])
  have hsum : ((NPL T.toPistonTrace).map (fun X => (T.cutA X N).length + 9 * T.pushes X N)).sum
      ≤ (NPL T.toPistonTrace).length * (3 * N + 3 * rowK T.C) :=
    sum_map_le_const _ _ _ (fun X hX => per_cutter T hS hT X (by simpa [NPL] using hX) N)
  rw [sum_map_add', sum_map_mul', NPL_len] at hsum
  have hsnp := snp_eq T.toPistonTrace N
  have e1 : T.toPistonTrace.nActs N = (T.AN N).length := rfl
  have e2 : ((NPL T.toPistonTrace).map (fun X => (T.cutA X N).length)).sum
      = ((NPL T.toPistonTrace).map (fun e => ((T.attA N).filter (fun a => decide (T.cutter a = e))).length)).sum := rfl
  have e3 : ((NPL T.toPistonTrace).map (fun X => T.pushes X N)).sum = T.toPistonTrace.snp N := by
    rw [hsnp]; rfl
  have e4 : (T.C - T.nP) * (3 * N + 3 * rowK T.C) = 3 * (T.C - T.nP) * N + 3 * (T.C - T.nP) * rowK T.C := by
    rw [Nat.mul_add]; ac_rfl
  rw [e2, e3, e4] at hsum
  have : (T.attA N).length = ((T.AN N).filter T.att).length := rfl
  omega

/-- LAYER B assembled: a +x geometric trace is a PassTrace (given the per-row lemmas). -/
def toPassTrace (hS : RowBoundSingle) (hT : RowBoundTriple) (T : GeomTrace) : PassTrace where
  toPistonTrace := T.toPistonTrace
  κ := T.bnd + 3 * (T.C - T.nP) * rowK T.C
  pass := pass_of_rows hS hT T

/-- The +x speed bound 18/59 blocks/tick (6.1017 b/s) for geometric traces, conditional on the per-row lemmas. -/
theorem geom_bound (hS : RowBoundSingle) (hT : RowBoundTriple)
    (F : Nat → GeomTrace) (T : Nat) (v : V3) (c n β : Nat) (hc : 0 < c)
    (hF : ∀ K, (F K).C = c ∧ (F K).nP = n ∧ (F K).bnd = β ∧ (F K).toPushTrace.PeriodicUpTo K T v) :
    59 * v.norm1 ≤ 18 * T := by
  apply passBoundA (fun K => toPassTrace hS hT (F K)) T v c n (β + 3 * (c - n) * rowK c) hc
  intro K
  obtain ⟨h1, h2, h3, h4⟩ := hF K
  refine ⟨h1, h2, ?_, h4⟩
  show (F K).bnd + 3 * ((F K).C - (F K).nP) * rowK (F K).C = _
  rw [h1, h2, h3]

end UM.Myren
