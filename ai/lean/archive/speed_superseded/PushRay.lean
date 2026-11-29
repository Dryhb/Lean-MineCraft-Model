import UM.Speed.ShadowPlan
import UM.Speed.PullOne
namespace UM.Speed
open UM

theorem rel_rel (p : Pos) (d : Dir) (a b : Int) : (p.rel d a).rel d b = p.rel d (a + b) := by
  cases d <;> simp [Pos.rel, Dir.step] <;> omega

theorem rel_inj (p : Pos) (d : Dir) (a b : Int) (h : p.rel d a = p.rel d b) : a = b := by
  cases d <;> simp [Pos.rel, Dir.step, Pos.mk.injEq] at h <;> omega

def ray (p : Pos) (dir : Dir) (k : Nat) : List Pos := (List.range k).map (fun (i : Nat) => p.rel dir ((i : Int) + 1))

theorem idx_none (p : Pos) (dir : Dir) (i : Nat) : idxOf (ray p dir i) (p.rel dir ((i : Int) + 1)) = none := by
  unfold idxOf ray
  rw [List.findIdx?_eq_none_iff]
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  rw [beq_eq_false_iff_ne]
  intro h
  have := rel_inj _ _ _ _ h
  omega

theorem fwd (s : St) (p : Pos) (dir : Dir) (hsf : SlimeFree s) :
    ∀ (n : Nat) (r : RSt) (ba i : Nat) (b : Bool) (r' : RSt), i ≤ 12 → r.toPush = ray p dir i →
      forward s (RCtx.mk' p dir true) n r (p.rel dir 1) ba i = some (b, r') → b = true →
      ∃ k, k ≤ 12 ∧ r'.toPush = ray p dir k := by
  intro n
  induction n with
  | zero => intro r ba i b r' _ _ h; simp [forward] at h
  | succ n ih =>
    intro r ba i b r' hi hr h hb
    rw [forward.eq_2] at h
    simp only [RCtx.mk', Bool.false_eq_true, ite_true, rel_rel] at h
    have e : (1 : Int) + (i : Int) = (i : Int) + 1 := by omega
    simp only [e, hr, idx_none] at h
    split at h
    · cases h; exact ⟨i, hi, hr⟩
    · split at h
      · simp at h; obtain ⟨rfl, rfl⟩ := h; contradiction
      · split at h
        · simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨i, hi, by simp [hr]⟩
        · split at h
          · simp at h; obtain ⟨rfl, rfl⟩ := h; simp at hb
          · rename_i hlen
            have hl : (ray p dir i).length = i := by simp [ray]
            have hi' : i + 1 ≤ 12 := by omega
            refine ih _ _ _ _ _ hi' ?_ h hb
            simp only [hr, ray, List.range_succ, List.map_append, List.map_cons, List.map_nil]

theorem rl_id (s : St) (c : RCtx) (hsf : SlimeFree s) (r : RSt) :
    ∀ (m i : Nat), r.toPush.length ≤ i + m → resolveLoop s c (m + 1) r i = some (true, r) := by
  intro m
  induction m with
  | zero =>
    intro i hl
    rw [resolveLoop.eq_2]
    have : r.toPush[i]? = none := by simp; omega
    simp [this]
  | succ m ih =>
    intro i hl
    rw [resolveLoop.eq_2]
    cases hg : r.toPush[i]? with
    | none => simp
    | some q =>
      simp only [sticky_free hsf q, Bool.false_eq_true, ite_false]
      exact ih (i + 1) (by omega)

theorem pushRay (s : St) (p : Pos) (dir : Dir) (r : RSt) (hsf : SlimeFree s)
    (h : resolve s p dir true = some (true, r)) :
    ∃ k : Nat, k ≤ 12 ∧ r.toPush = (List.range k).map (fun (i : Nat) => p.rel dir ((i : Int) + 1)) := by
  have hfin : ∀ r0 : RSt, (∃ k, k ≤ 12 ∧ r0.toPush = ray p dir k) →
      resolveLoop s (RCtx.mk' p dir true) 64 r0 0 = some (true, r0) := by
    rintro r0 ⟨k, hk, hr⟩
    refine rl_id s _ hsf r0 63 0 ?_
    rw [hr]; simp [ray]; omega
  unfold resolve at h
  simp only [RCtx.mk', ite_true, Bool.true_and] at h
  rw [show resolverFuel = 4096 from rfl] at h
  split at h
  · split at h
    · cases h; exact ⟨0, by omega, by simp [ray]⟩
    · simp at h
  · rename_i hnp
    have hnp' : ¬ (!s.isPushable (s.get (p.rel dir)) (p.rel dir) dir false dir) = true := hnp
    rw [show (4096 : Nat) = 4095 + 1 from rfl, addBlockLine.eq_2] at h
    simp only [RCtx.mk', ite_true, hnp'] at h
    have hst := sticky_free hsf (p.rel dir)
    have hz : (p.rel dir).rel dir.opp ((0 : Nat) : Int) = p.rel dir := by
      cases dir <;> simp [Pos.rel, Dir.step, Dir.opp]
    by_cases hA : (s.get (p.rel dir)).isAir = true
    · simp only [hA, ite_true] at h
      rw [show (64 : Nat) = 63 + 1 from rfl] at h
      rw [rl_id s _ hsf {} 63 0 (by simp)] at h
      cases h; exact ⟨0, by omega, by simp⟩
    by_cases hP : (p.rel dir == p) = true
    · simp only [hA, hP, Bool.false_eq_true, ite_true, ite_false] at h
      rw [show (64 : Nat) = 63 + 1 from rfl] at h
      rw [rl_id s _ hsf {} 63 0 (by simp)] at h
      cases h; exact ⟨0, by omega, by simp⟩
    simp only [hA, hP, Bool.false_eq_true, ite_false, List.contains_nil, List.length_nil] at h
    rw [show (16 : Nat) = 15 + 1 from rfl, stickyChain.eq_2] at h
    simp only [hst, Bool.not_false, ite_true, show ¬ (1 + 0 > 12) by omega, ite_false] at h
    simp only [RCtx.mk', ite_true, List.range_one, List.reverse_singleton, List.map_cons, List.map_nil,
      List.nil_append, hz] at h
    cases hf : forward s (RCtx.mk' p dir true) 4095 { toPush := [p.rel dir] } (p.rel dir) 1 1 with
    | none =>
      have hf' : forward s { pistonPos := p, pistonDir := dir, pushDir := dir, extending := true } 4095
          { toPush := [p.rel dir] } (p.rel dir) 1 1 = none := hf
      rw [hf'] at h; simp at h
    | some v =>
      obtain ⟨b, r1⟩ := v
      have hf' : forward s { pistonPos := p, pistonDir := dir, pushDir := dir, extending := true } 4095
          { toPush := [p.rel dir] } (p.rel dir) 1 1 = some (b, r1) := hf
      rw [hf'] at h
      cases b
      · simp at h
      · obtain ⟨k, hk, hk2⟩ := fwd s p dir hsf 4095 { toPush := [p.rel dir] } 1 1 true r1 (by omega)
          (by simp [ray]) hf rfl
        have := hfin r1 ⟨k, hk, hk2⟩
        have h2 : resolveLoop s (RCtx.mk' p dir true) 64 r1 0 = some (true, r) := h
        rw [this] at h2
        cases h2
        exact ⟨k, hk, hk2⟩
end UM.Speed
#print axioms UM.Speed.pushRay
