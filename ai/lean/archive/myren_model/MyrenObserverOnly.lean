import UM.MyrenBeta

/-!
  UM.MyrenObserverOnly : observer-only subclass.  Every action is observer-driven, so the pusher is busy
  >= 3 + 2 ticks (rise at t, off at t+2): beta a >= 2 for every action.  Beta bound with b = 2, q = 1:
  (39 + 2) |v| <= 12 T, i.e. speed <= 12/41 blocks/tick = 240/41 = 5.8537 b/s (no density, no power-loss counting).
  The report's 5.847 additionally uses the density refinement and mu >= s/30 (not part of this theorem).
-/

namespace UM.Myren

theorem observer_only (F : Nat → BetaTrace) (T : Nat) (v : V3) (B : Nat)
    (hF : ∀ K, 0 < (F K).C ∧ (F K).toPushTrace.PeriodicUpTo K T v ∧ (F K).βmax ≤ B ∧
      ∀ a ∈ (F K).acts, 2 ≤ (F K).β a) :
    41 * v.norm1 ≤ 12 * T := by
  have := beta_avg_bound F T v B 2 1 (fun K => by
    obtain ⟨h1, h2, h3, h4⟩ := hF K
    refine ⟨h1, h2, h3, fun N => ?_⟩
    have := sum_map_le' (Apref (F K).toPushTrace N) (fun _ => 2) (F K).β
      (fun a ha => h4 a (List.mem_filter.1 ha).1)
    rw [sum_map_const'] at this
    omega)
  omega

end UM.Myren
