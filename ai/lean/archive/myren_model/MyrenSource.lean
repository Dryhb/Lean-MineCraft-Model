/-
  UM.MyrenSource : power-source locality accounting (IDEAS idea 2/3), abstract part.
  Extra axiom on top of PistonTrace (to be discharged by the engine bridge, research/idea2/REPORT.md):
    sources are non-pistons, and in every tick at most K * (#sources) extension acts happen
    (each act needs a non-moving source block nearby; one source block powers <= K pistons per tick).
  Stated over families F K (constant C,nP,nS,K; K-th trace periodic up to K periods).
  Here `acts` are read as EXTENSIONS (see REPORT: sticky pulls need K -> 2K).
  Result: C*|v| <= 12*K*(#sources)*T, and with density_bound the strict 13|v| < 4T for every flying machine with T>0.
-/
import UM.MyrenDensityProof

namespace UM.Myren

structure SourceTrace extends PistonTrace where
  isSrc : Fin C → Bool
  srcNonPiston : ∀ b, isSrc b = true → isPiston b = false
  K : Nat
  perTick : ∀ t, (acts.filter (fun a => a.time == t)).length
      ≤ K * ((List.finRange C).filter isSrc).length

def SourceTrace.nS (Q : SourceTrace) : Nat := ((List.finRange Q.C).filter Q.isSrc).length

theorem filter_lt_succ {C : Nat} (l : List (Act C)) (N : Nat) :
    (l.filter (fun a => decide (a.time < N + 1))).length
      ≤ (l.filter (fun a => decide (a.time < N))).length + (l.filter (fun a => a.time == N)).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h1 : a.time < N
    · have h2 : a.time < N + 1 := by omega
      have h3 : (a.time == N) = false := by simp; omega
      simp [h1, h2, h3]; omega
    · by_cases h4 : a.time == N
      · have h5 : a.time < N + 1 := by simp at h4; omega
        simp [h1, h4, h5]; simp at h4; omega
      · have h5 : ¬ a.time < N + 1 := by simp at h4; omega
        simp [h1, h4, h5]; omega

theorem apref_le (Q : SourceTrace) (N : Nat) :
    (Apref Q.toPushTrace N).length ≤ N * (Q.K * Q.nS) := by
  induction N with
  | zero => simp [Apref]
  | succ N ih =>
    have h1 := filter_lt_succ Q.acts N
    have h2 := Q.perTick N
    have e : (N + 1) * (Q.K * Q.nS) = N * (Q.K * Q.nS) + Q.K * Q.nS := by rw [Nat.succ_mul]
    simp only [Apref] at ih ⊢
    simp only [SourceTrace.nS] at ih e ⊢
    omega

theorem countP_add_le {α : Type} (p q : α → Bool) (l : List α) (h : ∀ x ∈ l, ¬ (p x = true ∧ q x = true)) :
    l.countP p + l.countP q ≤ l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (List.mem_cons_self ..)
    simp only [List.countP_cons, List.length_cons]
    cases hp : p x <;> cases hq : q x <;> simp_all <;> omega

theorem nS_le (Q : SourceTrace) : Q.nS + Q.nP ≤ Q.C := by
  have := countP_add_le Q.isSrc Q.isPiston (List.finRange Q.C) (by
    intro x _ ⟨h1, h2⟩
    have := Q.srcNonPiston x h1
    simp_all)
  simpa [SourceTrace.nS, PistonTrace.nP, List.countP_eq_length_filter] using this

/-- Source bound: total displacement of all blocks per period <= 12 K (#sources) T. -/
theorem source_bound_one (Q : SourceTrace) (T : Nat) (v : V3)
    (hper : Q.toPushTrace.PeriodicUpTo 1 T v) : Q.C * v.norm1 ≤ 12 * (Q.K * Q.nS) * T := by
  have hS := dens_all Q.toPistonTrace T
  have hS12 := dens_S12 Q.toPistonTrace T
  have hA := apref_le Q T
  have e1 : ((Q.toPushTrace.total T).sub (Q.toPushTrace.total 0)).norm1 = (Q.C * 1) * v.norm1 := by
    have := hper 1 (Nat.le_refl _)
    rw [Nat.one_mul] at this
    rw [this, norm_smul_part]
    have : (((Q.C : Int) * ((1 : Nat) : Int)).natAbs) = Q.C * 1 := by simp
    rw [this]
  rw [e1] at hS
  have e3 : 12 * (Q.K * Q.nS) * T = 12 * (T * (Q.K * Q.nS)) := by ac_rfl
  have e4 : Q.C * 1 * v.norm1 = Q.C * v.norm1 := by ac_rfl
  omega

/-- Source family: constant C = c, nP = n, nS = s, K = κ; the K-th trace periodic up to K periods. -/
def SrcFam (F : Nat → SourceTrace) (T : Nat) (v : V3) (c n s κ : Nat) : Prop :=
  ∀ K, (F K).C = c ∧ (F K).nP = n ∧ (F K).nS = s ∧ (F K).K = κ ∧
    (F K).toPushTrace.PeriodicUpTo K T v ∧ (F K).toPistonTrace.PeriodicPUpTo K T v

/-- Source bound: total displacement of all blocks per period <= 12 K (#sources) T. -/
theorem source_bound (F : Nat → SourceTrace) (T : Nat) (v : V3) (c n s κ : Nat)
    (hF : SrcFam F T v c n s κ) : c * v.norm1 ≤ 12 * (κ * s) * T := by
  obtain ⟨h1, _, h3, h4, h5, _⟩ := hF 1
  have := source_bound_one (F 1) T v h5
  rwa [h1, h3, h4] at this

/-- Strict uniform bound: any (periodic, piston-periodic) source family with T > 0 has 13 |v| < 4 T. -/
theorem strict_bound (F : Nat → SourceTrace) (T : Nat) (v : V3) (c n s κ : Nat) (hT : 0 < T) (hC : 0 < c)
    (hF : SrcFam F T v c n s κ) :
    13 * v.norm1 < 4 * T := by
  have h1 := density_bound (fun K => (F K).toPistonTrace) T v c n hC
    (fun K => by obtain ⟨a, b, _, _, d, e⟩ := hF K; exact ⟨a, b, d, e⟩)
  have h2 := source_bound F T v c n s κ hF
  have h3 : s + n ≤ c := by
    obtain ⟨a, b, d, _⟩ := hF 0
    have := nS_le (F 0); rwa [a, b, d] at this
  refine Nat.lt_of_not_le (fun hcon => ?_)
  have hV : 0 < v.norm1 := by
    rcases Nat.eq_zero_or_pos v.norm1 with h | h
    · rw [h] at hcon; omega
    · exact h
  generalize v.norm1 = V at *
  have hm := Nat.mul_le_mul_left n hcon
  have e5 : V * (c + 12 * n) = V * c + 12 * (V * n) := by rw [Nat.mul_add]; ac_rfl
  have e6 : 4 * n * T = n * (4 * T) := by ac_rfl
  have e7 : n * (13 * V) = 13 * (V * n) := by ac_rfl
  have hVn : V * c ≤ V * n := by omega
  have hcn : c ≤ n := Nat.le_of_mul_le_mul_left hVn hV
  have hs : s = 0 := by omega
  subst hs
  have h4 := Nat.mul_pos hC hV
  have h5 : 12 * (κ * 0) * T = 0 := by simp
  omega

end UM.Myren
