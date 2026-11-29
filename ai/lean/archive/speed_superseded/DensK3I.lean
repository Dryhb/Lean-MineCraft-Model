import UM.Speed.DensK
import UM.Speed.DensK3
import UM.Speed.InvLow11
namespace UM.Speed
open UM

theorem invSpecI3 (hL : LowPhases) : InvSpecI Inv3 :=
  ⟨fun n s h hh ho => ⟨(invSpecJM_of mvPhases).1 n s h.1 hh ho, hL.1 n s h.2 ho⟩,
   fun n s h hh ho => ⟨(invSpecJM_of mvPhases).2.1 n s h.1 hh ho, hL.2.1 n s h.2 ho⟩,
   fun n s h hh ho => ⟨(invSpecJM_of mvPhases).2.2 n s h.1 hh ho, hL.2.2 n s h.2 ho⟩⟩

theorem tick_coreK3 (hF : FrameSpec) (hI : InvSpecI Inv3) (hH : HandSpec) (h1 : P1K) (h2 : P2K3) (h3 : P3K)
    {n : Nat} {s a0 a1 a2 a3 a4 : St} (ha0 : a0 = pre s) (ha1 : a1 = ph1 n a0)
    (ha2 : a2 = ph2 n a1) (ha3 : a3 = mid a2) (ha4 : a4 = ph3 n a3) (hinv : Inv3 s)
    (hso : s.oos = none) (hso' : a4.oos = none) (hnz : zeroTicks a4 = zeroTicks s) :
    ∃ M, MovesOK M ∧ (∀ k, k .piston = true → k .stickyPiston = true → AcctK k (sumK k M) M.length 1 s a4) ∧
      Inv3 a4 ∧ a4.handling = false ∧ Frame s a4 := by
  have hpre : ∀ s, Inv3 s → Inv3 (pre s) := fun _ h => ⟨inv''_same h.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, fun j hj hr => h.2 j hj hr⟩
  have hmid : ∀ s, Inv3 s → Inv3 (mid s) := fun _ h => ⟨inv''_same h.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, fun j hj hr => h.2 j hj hr⟩
  have f0 : Frame s a0 := by rw [ha0]; exact frame_pre s
  have f1 : Frame a0 a1 := by rw [ha1]; exact hF.1 n a0
  have f2 : Frame a1 a2 := by rw [ha2]; exact hF.2.1 n a1
  have f3 : Frame a2 a3 := by rw [ha3]; exact frame_mid a2
  have f4 : Frame a3 a4 := by rw [ha4]; exact hF.2.2 n a3
  have o4 : a3.oos = none := oos_back f4 hso'
  have o3 : a2.oos = none := oos_back f3 o4
  have o2 : a1.oos = none := oos_back f2 o3
  have o1 : a0.oos = none := oos_back f1 o2
  have z0 : zeroTicks s ≤ zeroTicks a0 := zt_mono f0.1
  have z1 := zt_mono f1.1
  have z2 := zt_mono f2.1
  have z3 := zt_mono f3.1
  have z4 := zt_mono f4.1
  have hl0 : a0.handling = true := by rw [ha0]; rfl
  have hl3 : a3.handling = false := by rw [ha3]; rfl
  have hi0 : Inv3 a0 := by rw [ha0]; exact hpre _ hinv
  have hl1 : a1.handling = true := by
    have := hH.1 n a0; rw [← ha1] at this; rw [this]; exact hl0
  have hi1 : Inv3 a1 := by
    rw [ha1]; exact hI.1 n a0 hi0 hl0 (by rw [← ha1]; exact o2)
  have hi2 : Inv3 a2 := by
    rw [ha2]; exact hI.2.1 n a1 hi1 hl1 (by rw [← ha2]; exact o3)
  have hi3 : Inv3 a3 := by rw [ha3]; exact hmid _ hi2
  have hi4 : Inv3 a4 := by
    rw [ha4]; exact hI.2.2 n a3 hi3 hl3 (by rw [← ha4]; exact hso')
  have hl4 : a4.handling = false := by
    have := hH.2 n a3; rw [← ha4] at this; rw [this]; exact hl3
  have nz1 : NZ a0 a1 := by unfold NZ at *; omega
  have nz2 : NZ a1 a2 := by unfold NZ at *; omega
  have nz3 : NZ a3 a4 := by unfold NZ at *; omega
  obtain ⟨M, hM, A2⟩ := h2 n a1 hi1 hl1 o2 (by rw [← ha2]; exact o3) (by rw [← ha2]; exact nz2)
  refine ⟨M, hM, fun k hp hs => ?_, hi4, hl4, ?_⟩
  · have A0 : AcctK k 0 0 0 s a0 := acctK_view (by rw [ha0]; rfl)
    have A1 : AcctK k 0 0 0 a0 a1 := by
      have := h1 n a0 hi0.1 hl0 (by rw [ha0]; exact hso) (by rw [← ha1]; exact o2) (by rw [← ha1]; exact nz1) k
      rw [← ha1] at this; exact this
    have A3 : AcctK k 0 0 0 a2 a3 := acctK_view (by rw [ha3]; rfl)
    have A4 : AcctK k 0 0 1 a3 a4 := by
      have := h3 n a3 hi3.1 hl3 o4 (by rw [← ha4]; exact hso') (by rw [← ha4]; exact nz3) k
      rw [← ha4] at this; exact this
    have A2' : AcctK k (sumK k M) M.length 0 a1 a2 := by rw [ha2]; exact A2 k hp hs
    have B1 := A0.comp A1 f0 f1.1
    have B2 := B1.comp A2' (frame_trans f0 f1) f2.1
    have B3 := B2.comp A3 (frame_trans (frame_trans f0 f1) f2) f3.1
    have B4 := B3.comp A4 (frame_trans (frame_trans (frame_trans f0 f1) f2) f3) f4.1
    exact B4.cast (by omega) (by omega) (by omega)
  · exact frame_trans (frame_trans (frame_trans (frame_trans f0 f1) f2) f3) f4

theorem tick_stepK3 (hF : FrameSpec) (hI : InvSpecI Inv3) (hH : HandSpec) (h1 : P1K) (h2 : P2K3) (h3 : P3K)
    {s s' : St} (hw : WFI Inv3 s) (hs : StepNZT s s') :
    ∃ M, MovesOK M ∧ (∀ k, k .piston = true → k .stickyPiston = true → AcctK k (sumK k M) M.length 1 s s') ∧
      WFI Inv3 s' ∧ Frame s s' := by
  obtain ⟨⟨hso, n, hrun, hso'⟩, hnz⟩ := hs
  have hrun : s' = ph3 n (mid (ph2 n (ph1 n (pre s)))) := hrun.symm
  obtain ⟨M, hM, A, hi, hl, f⟩ := tick_coreK3 hF hI hH h1 h2 h3 (n := n) (s := s) (a0 := pre s)
    (a1 := ph1 n (pre s)) (a2 := ph2 n (ph1 n (pre s))) (a3 := mid (ph2 n (ph1 n (pre s))))
    (a4 := s') rfl rfl rfl rfl hrun hw.1 hso hso' hnz
  exact ⟨M, hM, A, ⟨hi, hl⟩, f⟩

theorem chainK3 (hF : FrameSpec) (hI : InvSpecI Inv3) (hH : HandSpec) (h1 : P1K) (h2 : P2K3) (h3 : P3K) :
    ∀ (T : Nat) {s s' : St}, WFI Inv3 s → ReachNZT T s s' →
    ∃ M, MovesOK M ∧ (∀ k, k .piston = true → k .stickyPiston = true → AcctK k (sumK k M) M.length T s s') ∧
      Frame s s' := by
  intro T
  induction T with
  | zero =>
    intro s s' _ h
    have : s' = s := h
    subst this
    exact ⟨[], fun m hm => absurd hm (by simp), fun k _ _ => acctK_view rfl, frame_refl _⟩
  | succ k ih =>
    intro s s' hw ⟨m, hs, hr⟩
    obtain ⟨M1, hM1, A1, hwm, f1⟩ := tick_stepK3 hF hI hH h1 h2 h3 hw hs
    obtain ⟨M2, hM2, A2, f2⟩ := ih hwm hr
    refine ⟨M1 ++ M2, movesOK_append hM1 hM2, fun c hp hs' => ?_, frame_trans f1 f2⟩
    have := (A1 c hp hs').comp (A2 c hp hs') f1 f2.1
    rw [sumK_append, List.length_append]
    exact this.cast rfl rfl (Nat.add_comm _ _)

theorem densityFrom3 : DensityFrom3 := by
  intro hLP h2 s T v ⟨hw, hT, _, _, s', hr, hobs⟩ L hL hLc
  obtain ⟨M, hM, A, f⟩ := chainK3 frameSpec (invSpecI3 hLP) handSpec p1K h2 p3K T hw hr
  obtain ⟨L0, hc⟩ := cover_exists f L hLc
  have Aa := A allT rfl rfl
  have Ap := A pistonT rfl rfl
  obtain ⟨a1, a2⟩ := bound_k allT Aa f hc hobs
  obtain ⟨b1, b2⟩ := bound_k pistonT Ap f hc hobs
  have hS := sumK_all_le M hM
  have cr : ∀ k, ∀ p, s.view.realK k p = true → p ∈ L := fun k p hp =>
    hLc p (real_nonair _ _ (realK_split hp).1)
  have cr0 : ∀ k, ∀ p, s.view.realK k p = true → p ∈ L0 := fun k p hp =>
    hc.2.1 p (real_nonair _ _ (realK_split hp).1)
  have i1 := (indepK allT s.view ⟨0,0,0⟩ hL hc.1 (cr allT) (cr0 allT)).1
  have i2 := (indepK pistonT s.view ⟨0,0,0⟩ hL hc.1 (cr pistonT) (cr0 pistonT)).1
  rw [← i1] at a1 a2
  rw [← i2] at b1 b2
  generalize cntK allT L s.view = C at *
  generalize cntK pistonT L s.view = n at *
  generalize sumK allT M = Sa at *
  generalize sumK pistonT M = Sp at *
  generalize M.length = P at *
  have e1 : v.norm1 * (C + 12 * n) = C * v.norm1 + 12 * (n * v.norm1) := by
    rw [Nat.mul_add, Nat.mul_comm v.norm1 C, Nat.mul_left_comm, Nat.mul_comm v.norm1 n]
  have e2 : 4 * n * T = 4 * (T * n) := by rw [Nat.mul_assoc, Nat.mul_comm n T]
  rw [e1, e2]
  omega


theorem densityBound3_of (h : P2K3) : DensityBound3 := densityFrom3 lowPhases h

end UM.Speed
#print axioms UM.Speed.densityFrom3
#print axioms UM.Speed.densityBound3_of
