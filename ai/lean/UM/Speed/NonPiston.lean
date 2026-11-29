/-
  UM.Speed.NonPiston : an all-piston machine cannot move (NonPistonK3'), from two TRACKED engine hypotheses.

  TRACKED HYPOTHESES (engine facts, stated as Props, not proved here; every theorem below that uses them takes
  them as explicit arguments `h1 : PistonOnlyStep` / `h2 : UnpoweredStep`):
    PistonOnlyStep : a tick keeps "every real block, carried ones included, is a piston"
                     (no block is created; pistons only move pistons).
    UnpoweredStep  : in such a world there is no power source, so during a tick no piston becomes extended,
                     and if no extended piston retracted, no real block moved (the retraction-event edge cases,
                     e.g. an event aimed at a non-extended piston, are excluded by this hypothesis).
  Proof idea: along the period extended pistons only disappear; the end state is the start state shifted by v, so the
  finite set of extended cells is shifted into itself, hence empty when v ≠ 0; then nothing moves, so the finite set of
  real cells is shifted into itself, hence empty, contradicting "≥ 1 real block".
-/
import UM.Speed.SlimeFreeDens
import UM.Speed.Strict3J
import UM.ModelFacts6

namespace UM.Speed
open UM

def extB : BS → Bool
  | .piston _ _ true => true
  | _ => false

/-- every real block (a moving cell: the block it carries) is a piston. -/
def PistonOnly (s : St) : Prop := ∀ p, s.view.real p = true → pistonT (s.view.blk p).btype = true

/-- [TRACKED HYPOTHESIS 1] an all-piston state stays all-piston for one tick (carried blocks included). -/
def PistonOnlyStep : Prop :=
  ∀ s s', WFI Inv3' s → StepNZT s s' → PistonOnly s → PistonOnly s'

/-- [TRACKED HYPOTHESIS 2] an all-piston tick: no piston becomes extended; if no extended piston is lost,
    every cell keeps its realness (nothing moved). -/
def UnpoweredStep : Prop :=
  ∀ s s', WFI Inv3' s → StepNZT s s' → PistonOnly s →
    (∀ p, extB (s'.world p) = true → extB (s.world p) = true) ∧
    ((∀ p, extB (s.world p) = true → extB (s'.world p) = true) → ∀ p, s'.view.real p = s.view.real p)

/-! ## A finite set shifted into itself by v ≠ 0 is empty -/

def mulV (i : Nat) (v : Vec) : Vec := ⟨(i : Int) * v.x, (i : Int) * v.y, (i : Int) * v.z⟩

theorem shift_mulV_succ (q : Pos) (i : Nat) (v : Vec) :
    q.shift (mulV (i + 1) v) = (q.shift (mulV i v)).shift v := by
  simp only [Pos.shift, mulV, Pos.mk.injEq]; push_cast
  refine ⟨?_, ?_, ?_⟩ <;> rw [Int.add_mul, Int.one_mul, Int.add_assoc]

theorem fin_shift (P : Pos → Prop) (v : Vec) (hv : v.norm1 ≠ 0) (L : List Pos)
    (hP : ∀ q, P q → P (q.shift v)) (hL : ∀ q, P q → q ∈ L) : ∀ q, ¬ P q := by
  intro q hq
  have hall : ∀ i, P (q.shift (mulV i v)) := by
    intro i; induction i with
    | zero =>
      have : q.shift (mulV 0 v) = q := by simp [Pos.shift, mulV]
      rw [this]; exact hq
    | succ i ih => rw [shift_mulV_succ]; exact hP _ ih
  have hne : v.x ≠ 0 ∨ v.y ≠ 0 ∨ v.z ≠ 0 := by
    simp only [Myren.V3.norm1] at hv
    by_cases a : v.x = 0
    · by_cases b : v.y = 0
      · right; right; intro c; apply hv; rw [a, b, c]; rfl
      · exact Or.inr (Or.inl b)
    · exact Or.inl a
  let l := (List.range ((dd L).length + 1)).map (fun i => q.shift (mulV i v))
  have hinj : ∀ i j : Nat, q.shift (mulV i v) = q.shift (mulV j v) → i = j := by
    intro i j hij
    simp only [Pos.shift, mulV, Pos.mk.injEq] at hij
    obtain ⟨e1, e2, e3⟩ := hij
    have : (i : Int) = (j : Int) := by
      rcases hne with h | h | h
      · exact Int.eq_of_mul_eq_mul_right h (by omega)
      · exact Int.eq_of_mul_eq_mul_right h (by omega)
      · exact Int.eq_of_mul_eq_mul_right h (by omega)
    exact_mod_cast this
  have hnd : l.Nodup := by
    unfold List.Nodup; rw [List.pairwise_map]
    exact (List.nodup_range).imp (fun {i j} hij h => hij (hinj i j h))
  have hsub : ∀ x ∈ l, x ∈ dd L := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact mem_dd.2 (hL _ (hall i))
  have := UM.Facts6.nodup_len_le l (dd L) hnd hsub
  simp [l] at this
  omega

/-! ## Shift of the view -/

theorem real_shiftV {v : Vec} {V' V : View} (h : ShV v V' V) (p : Pos) : V'.real p = V.real (p.unshift v) := by
  unfold View.real; rw [h.1 p, h.2 p]

theorem unshift_shiftP (v : Vec) (q : Pos) : (q.shift v).unshift v = q := by
  simp [Pos.shift, Pos.unshift]

/-! ## The period chain -/

theorem chainNP (h1 : PistonOnlyStep) (h2 : UnpoweredStep) :
    ∀ (T : Nat) {s s' : St}, WFI Inv3' s → PistonOnly s → ReachNZT T s s' →
      (∀ p, extB (s'.world p) = true → extB (s.world p) = true) ∧
      ((∀ p, extB (s.world p) = true → extB (s'.world p) = true) → ∀ p, s'.view.real p = s.view.real p) := by
  intro T
  induction T with
  | zero =>
    intro s s' _ _ h
    have : s' = s := h
    subst this
    exact ⟨fun p hp => hp, fun _ _ => rfl⟩
  | succ k ih =>
    intro s s' hw hpo ⟨m, hs, hr⟩
    have hwm : WFI Inv3' m := by
      obtain ⟨⟨_, n, hrun, hmo⟩, _⟩ := hs
      rw [← hrun]; exact UM.Facts5.wfi_tick n s hw (by rw [hrun]; exact hmo)
    obtain ⟨e1, r1⟩ := h2 s m hw hs hpo
    obtain ⟨e2, r2⟩ := ih hwm (h1 s m hw hs hpo) hr
    refine ⟨fun p hp => e1 p (e2 p hp), fun hall p => ?_⟩
    have a : ∀ q, extB (s.world q) = true → extB (m.world q) = true := fun q hq => e2 q (hall q hq)
    have b : ∀ q, extB (m.world q) = true → extB (s'.world q) = true := fun q hq => hall q (e1 q hq)
    rw [r2 b p, r1 a p]

/-- STATIC (from the tracked hypotheses): a valid all-piston flying machine does not move. -/
theorem allPiston_static (h1 : PistonOnlyStep) (h2 : UnpoweredStep) (s : St) (T : Nat) (v : Vec)
    (hv : ValidFMI Inv3' s T v) (hpo : PistonOnly s) : v.norm1 = 0 := by
  obtain ⟨hw, _, ⟨L, hL⟩, ⟨p0, hp0⟩, s', hr, hobs⟩ := hv
  apply Classical.byContradiction; intro hv0
  have hsh := shv_of_obs hobs
  obtain ⟨he, hre⟩ := chainNP h1 h2 T hw hpo hr
  -- extended pistons: ext s (q - v) = ext s' q → ext s q, so the finite set ext s is shift-closed: empty
  have noExt : ∀ q, ¬ extB (s.world q) = true := by
    refine fin_shift (fun q => extB (s.world q) = true) v hv0 L (fun q hq => ?_) (fun q hq => hL q ?_)
    · have hw' : s'.world (q.shift v) = s.world ((q.shift v).unshift v) := hsh.1 _
      rw [unshift_shiftP] at hw'
      have h := he (q.shift v)
      rw [hw'] at h
      exact h hq
    · intro hq0; rw [hq0] at hq; cases hq
  have hreal := hre (fun q hq => absurd hq (noExt q))
  -- real cells: real s q = real s' (q + v) = real s (q + v)
  have := fin_shift (fun q => s.view.real q = true) v hv0 L
    (fun q hq => by
      have e := hreal (q.shift v)
      rw [real_shiftV hsh, unshift_shiftP] at e
      rw [← e]; exact hq)
    (fun q hq => hL q (real_nonair _ _ hq)) p0
  exact this hp0

/-! ## NonPistonK3' -/

theorem filter_len_eq {α} (L : List α) (P Q : α → Bool) (hPQ : ∀ x, P x = true → Q x = true)
    (h : (L.filter Q).length ≤ (L.filter P).length) : ∀ x ∈ L, Q x = true → P x = true := by
  induction L with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    have le_t : (t.filter P).length ≤ (t.filter Q).length := by
      clear ih h; induction t with
      | nil => simp
      | cons b u iu =>
        by_cases hb : P b = true
        · simp [hb, hPQ b hb]; exact iu
        · simp only [List.filter_cons, hb]
          by_cases hq : Q b = true
          · simp [hq]; omega
          · simp [hq]; exact iu
    intro x hx hqx
    by_cases hpa : P a = true
    · have hqa := hPQ a hpa
      simp only [List.filter_cons, hpa, hqa, ite_true, List.length_cons] at h
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact hpa
      · exact ih (by omega) x hx' hqx
    · by_cases hqa : Q a = true
      · simp only [List.filter_cons, hqa, ite_true, List.length_cons] at h
        simp only [hpa, Bool.false_eq_true, ite_false] at h
        omega
      · simp only [List.filter_cons, hqa, Bool.false_eq_true, ite_false] at h
        simp only [hpa, Bool.false_eq_true, ite_false] at h
        rcases List.mem_cons.1 hx with rfl | hx'
        · exact absurd hqx hqa
        · exact ih h x hx' hqx

/-- NonPistonK3' from the tracked hypotheses: a moving valid machine contains a non-piston real block. -/
theorem nonPistonK3'_of (h1 : PistonOnlyStep) (h2 : UnpoweredStep) : NonPistonK3' := by
  intro s T v hv hv0 L hL
  apply Classical.byContradiction; intro hlt
  have hle : cntK pistonT L s.view ≥ cntK allT L s.view := by omega
  have agree := filter_len_eq L (s.view.realK pistonT) (s.view.realK allT)
    (fun x hx => by simp [View.realK, allT] at hx ⊢; exact hx.1) hle
  apply hv0
  refine allPiston_static h1 h2 s T v hv (fun p hp => ?_)
  by_cases hpL : p ∈ L
  · have := agree p hpL (by simp [View.realK, allT, hp])
    simp [View.realK] at this; exact this.2
  · exfalso
    have hair : s.world p = .air := Classical.byContradiction fun h => hpL (hL.2 p h)
    have := real_nonair _ _ hp
    exact this hair

/-- POWER BOUND for every valid machine, from the tracked hypotheses: |v|₁ (13 C − 12) ≤ 4 (C − 1) T. -/
theorem powerBound3'_tracked (h1 : PistonOnlyStep) (h2 : UnpoweredStep) : PowerBound3' :=
  powerBound3'_of (nonPistonK3'_of h1 h2)

/-- STRICT BOUND for every moving valid machine, from the tracked hypotheses: 13 |v|₁ < 4 T. -/
theorem strictBound3'_tracked (h1 : PistonOnlyStep) (h2 : UnpoweredStep) : StrictBound3' :=
  strictBound3'_of (nonPistonK3'_of h1 h2)

end UM.Speed
#print axioms UM.Speed.allPiston_static
#print axioms UM.Speed.nonPistonK3'_of
#print axioms UM.Speed.strictBound3'_tracked

namespace UM.Speed
open UM

theorem reachAx_nzt (ax : Axis) : ∀ (T : Nat) {s s' : St}, ReachAx ax T s s' → ReachNZT T s s' := by
  intro T
  induction T with
  | zero => intro s s' h; exact h
  | succ k ih => intro s s' ⟨m, hs, _, _, _, hr⟩; exact ⟨m, hs, ih hr⟩

/-- SLIME-FREE AXIS + DENSITY + NON-PISTON (from the tracked hypotheses): every moving slime-free axis machine
    satisfies |v|₁ (13 C − 12 + 11 r) ≤ 4 (C − 1) T. -/
theorem slimeFreeDens_tracked (h1 : PistonOnlyStep) (h2 : UnpoweredStep) (s : St) (T : Nat) (v : Vec) (d : Dir)
    (hv : ValidAx s T v d) (hv0 : v.norm1 ≠ 0) (L : List Pos) (hL : L.Nodup) (hc : ∀ p, s.world p ≠ .air → p ∈ L) :
    v.norm1 * (13 * cntK allT L s.view - 12 * 1 + 11 * rearCnt L s.view d) ≤ 4 * (cntK allT L s.view - 1) * T := by
  obtain ⟨hw, hT, hfin, hreal, _, _, _, s', hr, hobs⟩ := id hv
  have hF : ValidFMI Inv3' s T v := ⟨hw, hT, hfin, hreal, s', reachAx_nzt d.axis T hr, hobs⟩
  have := nonPistonK3'_of h1 h2 s T v hF hv0 L ⟨hL, hc⟩
  exact slimeFreeDensBound_m s T v d hv L hL hc 1 (by omega)

end UM.Speed
#print axioms UM.Speed.slimeFreeDens_tracked
