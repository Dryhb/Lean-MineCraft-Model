/- UM.Speed.ReduceI : `reduce` for an arbitrary (stronger) invariant I with I → Inv. -/
import UM.Speed.Reduce
namespace UM.Speed
open UM

def InvSpecI (I : St → Prop) : Prop :=
  (∀ n s, I s → s.handling = true → (ph1 n s).oos = none → I (ph1 n s)) ∧
  (∀ n s, I s → s.handling = true → (ph2 n s).oos = none → I (ph2 n s)) ∧
  (∀ n s, I s → s.handling = false → (ph3 n s).oos = none → I (ph3 n s))
def P2SpecI (I : St → Prop) : Prop :=
  ∀ n s, I s → s.handling = true → s.oos = none → (ph2 n s).oos = none → NZ s (ph2 n s) →
    ∃ S P, S ≤ 12 * P ∧ Acct S P 0 s (ph2 n s)
def WFI (I : St → Prop) (s : St) : Prop := I s ∧ s.handling = false
def ValidFMI (I : St → Prop) (s : St) (T : Nat) (v : Vec) : Prop :=
  WFI I s ∧ 0 < T ∧ (∃ L : List Pos, ∀ p, s.world p ≠ .air → p ∈ L) ∧ (∃ p, s.view.real p = true) ∧
  ∃ s', ReachNZT T s s' ∧ Obs.Eq s'.obs (s.obs.shift v)
def SpeedBoundI (I : St → Prop) : Prop := ∀ s T v, ValidFMI I s T v → 13 * v.norm1 ≤ 4 * T

theorem tick_coreI (I : St → Prop) (toI : ∀ s, I s → Inv s) (hpre : ∀ s, I s → I (pre s)) (hmid : ∀ s, I s → I (mid s)) (hF : FrameSpec) (hI : InvSpecI I) (hH : HandSpec) (h1 : P1Spec) (h2 : P2SpecI I)
    (h3 : P3Spec) {n : Nat} {s a0 a1 a2 a3 a4 : St} (ha0 : a0 = pre s) (ha1 : a1 = ph1 n a0)
    (ha2 : a2 = ph2 n a1) (ha3 : a3 = mid a2) (ha4 : a4 = ph3 n a3) (hinv : I s)
    (hso : s.oos = none) (hso' : a4.oos = none) (hnz : zeroTicks a4 = zeroTicks s) :
    ∃ S P, S ≤ 12 * P ∧ Acct S P 1 s a4 ∧ I a4 ∧ a4.handling = false ∧ Frame s a4 := by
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
  have hi0 : I a0 := by rw [ha0]; exact hpre _ hinv
  have hl1 : a1.handling = true := by
    have := hH.1 n a0; rw [← ha1] at this; rw [this]; exact hl0
  have hi1 : I a1 := by
    rw [ha1]; exact hI.1 n a0 hi0 hl0 (by rw [← ha1]; exact o2)
  have hi2 : I a2 := by
    rw [ha2]; exact hI.2.1 n a1 hi1 hl1 (by rw [← ha2]; exact o3)
  have hi3 : I a3 := by rw [ha3]; exact hmid _ hi2
  have hi4 : I a4 := by
    rw [ha4]; exact hI.2.2 n a3 hi3 hl3 (by rw [← ha4]; exact hso')
  have hl4 : a4.handling = false := by
    have := hH.2 n a3; rw [← ha4] at this; rw [this]; exact hl3
  have nz1 : NZ a0 a1 := by unfold NZ at *; omega
  have nz2 : NZ a1 a2 := by unfold NZ at *; omega
  have nz3 : NZ a3 a4 := by unfold NZ at *; omega
  have A0 : Acct 0 0 0 s a0 := acct_view (by rw [ha0]; rfl)
  have A1 : Acct 0 0 0 a0 a1 := by
    have := h1 n a0 (toI _ hi0) hl0 (by rw [ha0]; exact hso) (by rw [← ha1]; exact o2) (by rw [← ha1]; exact nz1)
    rw [← ha1] at this; exact this
  obtain ⟨S, P, hSP, A2⟩ := h2 n a1 hi1 hl1 o2 (by rw [← ha2]; exact o3) (by rw [← ha2]; exact nz2)
  have A3 : Acct 0 0 0 a2 a3 := acct_view (by rw [ha3]; rfl)
  have A4 : Acct 0 0 1 a3 a4 := by
    have := h3 n a3 (toI _ hi3) hl3 o4 (by rw [← ha4]; exact hso') (by rw [← ha4]; exact nz3)
    rw [← ha4] at this; exact this
  have A2' : Acct S P 0 a1 a2 := by rw [ha2]; exact A2
  have B1 := A0.comp A1 f0 f1.1
  have B2 := B1.comp A2' (frame_trans f0 f1) f2.1
  have B3 := B2.comp A3 (frame_trans (frame_trans f0 f1) f2) f3.1
  have B4 := B3.comp A4 (frame_trans (frame_trans (frame_trans f0 f1) f2) f3) f4.1
  refine ⟨S, P, hSP, B4.cast (by omega) (by omega) (by omega), hi4, hl4, ?_⟩
  exact frame_trans (frame_trans (frame_trans (frame_trans f0 f1) f2) f3) f4

theorem tick_stepI (I : St → Prop) (toI : ∀ s, I s → Inv s) (hpre : ∀ s, I s → I (pre s)) (hmid : ∀ s, I s → I (mid s)) (hF : FrameSpec) (hI : InvSpecI I) (hH : HandSpec) (h1 : P1Spec) (h2 : P2SpecI I)
    (h3 : P3Spec) {s s' : St} (hw : WFI I s) (hs : StepNZT s s') :
    ∃ S P, S ≤ 12 * P ∧ Acct S P 1 s s' ∧ WFI I s' ∧ Frame s s' := by
  obtain ⟨⟨hso, n, hrun, hso'⟩, hnz⟩ := hs
  have hrun : s' = ph3 n (mid (ph2 n (ph1 n (pre s)))) := hrun.symm
  obtain ⟨S, P, hSP, A, hi, hl, f⟩ := tick_coreI I toI hpre hmid hF hI hH h1 h2 h3 (n := n) (s := s) (a0 := pre s)
    (a1 := ph1 n (pre s)) (a2 := ph2 n (ph1 n (pre s))) (a3 := mid (ph2 n (ph1 n (pre s))))
    (a4 := s') rfl rfl rfl rfl hrun hw.1 hso hso' hnz
  exact ⟨S, P, hSP, A, ⟨hi, hl⟩, f⟩

theorem chainI (I : St → Prop) (toI : ∀ s, I s → Inv s) (hpre : ∀ s, I s → I (pre s)) (hmid : ∀ s, I s → I (mid s)) (hF : FrameSpec) (hI : InvSpecI I) (hH : HandSpec) (h1 : P1Spec) (h2 : P2SpecI I)
    (h3 : P3Spec) : ∀ (T : Nat) {s s' : St}, WFI I s → ReachNZT T s s' →
    ∃ S P, S ≤ 12 * P ∧ Acct S P T s s' ∧ Frame s s' := by
  intro T
  induction T with
  | zero =>
    intro s s' _ h
    have : s' = s := h
    subst this
    exact ⟨0, 0, Nat.le_refl _, acct_view rfl, frame_refl _⟩
  | succ k ih =>
    intro s s' hw ⟨m, hs, hr⟩
    obtain ⟨S1, P1, hS1, A1, hwm, f1⟩ := tick_stepI I toI hpre hmid hF hI hH h1 h2 h3 hw hs
    obtain ⟨S2, P2, hS2, A2, f2⟩ := ih hwm hr
    exact ⟨S1 + S2, P1 + P2, by omega, (A1.comp A2 f1 f2.1).cast rfl rfl (Nat.add_comm _ _),
      frame_trans f1 f2⟩


theorem reduceI (I : St → Prop) (toI : ∀ s, I s → Inv s) (hpre : ∀ s, I s → I (pre s)) (hmid : ∀ s, I s → I (mid s)) (hF : FrameSpec) (hI : InvSpecI I) (hH : HandSpec) (h1 : P1Spec) (h2 : P2SpecI I)
    (h3 : P3Spec) : SpeedBoundI I := by
  intro s T v ⟨hw, hT, ⟨Ls, hLs⟩, ⟨p0, hp0⟩, s', hr, hobs⟩
  obtain ⟨S, P, hSP, A, f⟩ := chainI I toI hpre hmid hF hI hH h1 h2 h3 T hw hr
  obtain ⟨L, hc⟩ := cover_exists f Ls hLs
  have hsh := shv_of_obs hobs
  let u : Vec := ⟨sgn v.x, sgn v.y, sgn v.z⟩
  have hu : u.unit := ⟨sgn_le _, sgn_le _, sgn_le _⟩
  obtain ⟨_, hq⟩ := A u L hu hc
  have cr : ∀ p, s.view.real p = true → p ∈ L := fun p hp => hc.2.1 p (real_nonair _ _ hp)
  have cr' : ∀ p, s'.view.real p = true → p ∈ L := fun p hp => cov_succ f hc p (real_nonair _ _ hp)
  obtain ⟨e1, e2, e3⟩ := shift_stats hsh u hc.1 cr cr'
  obtain ⟨q1, q2⟩ := hq e1
  have hC : 0 < cnt L s.view := by
    unfold cnt
    exact List.length_pos_of_mem (List.mem_filter.2 ⟨cr p0 hp0, hp0⟩)
  have hdv : dv u v = (v.norm1 : Int) := dv_sign v
  rw [e2, hdv] at q1
  rw [e3] at q2
  have a1 : cnt L s.view * v.norm1 ≤ S := by
    have : ((cnt L s.view * v.norm1 : Nat) : Int) ≤ (S : Int) := by
      push_cast; omega
    exact_mod_cast this
  have a2 : 13 * S ≤ 4 * (T * cnt L s.view) := by omega
  have a3 : cnt L s.view * (13 * v.norm1) ≤ cnt L s.view * (4 * T) := by
    have e1 : cnt L s.view * (13 * v.norm1) = 13 * (cnt L s.view * v.norm1) := Nat.mul_left_comm _ _ _
    have e2 : cnt L s.view * (4 * T) = 4 * (T * cnt L s.view) := by
      rw [Nat.mul_left_comm, Nat.mul_comm (cnt L s.view) T]
    omega
  exact Nat.le_of_mul_le_mul_left a3 hC

end UM.Speed
