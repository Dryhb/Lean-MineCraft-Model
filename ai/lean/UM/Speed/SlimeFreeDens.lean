/-
  UM.Speed.SlimeFreeDens : the slime-free axis bound merged with the density (piston-count) bound.
    One move record M per tick serves both block classes (all blocks, pistons) and the rear-row count, so
        |v|₁ (C + 12 n + 11 r) ≤ 4 n T        (C real blocks, n pistons, r rows parallel to the travel direction).
    It implies both earlier bounds (slimeFreeBound: n ≤ C; densityBound3': r ≥ 0).
    With m = C − n non-piston blocks:  |v|₁ (13 C − 12 m + 11 r) ≤ 4 (C − m) T.
-/
import UM.Speed.SlimeFreeFinal
import UM.Speed.DensK3J

namespace UM.Speed
open UM


theorem tick_coreRK (hP2R : P2R) (d : Dir)
    {n : Nat} {s a0 a1 a2 a3 a4 : St} (ha0 : a0 = pre s) (ha1 : a1 = ph1 n a0)
    (ha2 : a2 = ph2 n a1) (ha3 : a3 = mid a2) (ha4 : a4 = ph3 n a3) (hinv : Inv3' s)
    (hso : s.oos = none) (hso' : a4.oos = none) (hnz : zeroTicks a4 = zeroTicks s)
    (hsf : SlimeFreeS s) (hbe : SlimeFreeBE s) (hax4 : AxisStep d.axis s a4) :
    ∃ M, MovesOK M ∧ (∀ k : BType → Bool, k .piston = true → k .stickyPiston = true → AcctK k (sumK k M) M.length 1 s a4) ∧ RearOK d (ones M) s a4 ∧
      Inv3' a4 ∧ a4.handling = false ∧ Frame s a4 := by
  have hF := frameSpec
  have hI := invSpecI3' lowPhases hasLvPhases
  have hH := handSpec
  have hpre : ∀ s, Inv3' s → Inv3' (pre s) := fun _ h => ⟨inv''_same h.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, h.2⟩
  have hmid : ∀ s, Inv3' s → Inv3' (mid s) := fun _ h => ⟨inv''_same h.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, h.2⟩
  have f0 : Frame s a0 := by rw [ha0]; exact frame_pre s
  have f1 : Frame a0 a1 := by rw [ha1]; exact hF.1 n a0
  have f2 : Frame a1 a2 := by rw [ha2]; exact hF.2.1 n a1
  have f3 : Frame a2 a3 := by rw [ha3]; exact frame_mid a2
  have f4 : Frame a3 a4 := by rw [ha4]; exact hF.2.2 n a3
  have o4 : a3.oos = none := oos_back f4 hso'
  have o3 : a2.oos = none := oos_back f3 o4
  have o2 : a1.oos = none := oos_back f2 o3
  have o1 : a0.oos = none := oos_back f1 o2
  have z1 := zt_mono f1.1
  have z2 := zt_mono f2.1
  have z0 : zeroTicks s ≤ zeroTicks a0 := zt_mono f0.1
  have z3 := zt_mono f3.1
  have z4 := zt_mono f4.1
  have hl0 : a0.handling = true := by rw [ha0]; rfl
  have hl3 : a3.handling = false := by rw [ha3]; rfl
  have hi0 : Inv3' a0 := by rw [ha0]; exact hpre _ hinv
  have hl1 : a1.handling = true := by
    have := hH.1 n a0; rw [← ha1] at this; rw [this]; exact hl0
  have hi1 : Inv3' a1 := by
    rw [ha1]; exact hI.1 n a0 hi0 hl0 (by rw [← ha1]; exact o2)
  have hi2 : Inv3' a2 := by
    rw [ha2]; exact hI.2.1 n a1 hi1 hl1 (by rw [← ha2]; exact o3)
  have hi3 : Inv3' a3 := by rw [ha3]; exact hmid _ hi2
  have hi4 : Inv3' a4 := by
    rw [ha4]; exact hI.2.2 n a3 hi3 hl3 (by rw [← ha4]; exact hso')
  have hl4 : a4.handling = false := by
    have := hH.2 n a3; rw [← ha4] at this; rw [this]; exact hl3
  have nz1 : NZ a0 a1 := by unfold NZ at *; omega
  have nz2 : NZ a1 a2 := by unfold NZ at *; omega
  have nz3 : NZ a3 a4 := by unfold NZ at *; omega
  -- quiet / slime facts
  have q0 : Qs s a0 := by rw [ha0]; exact Qs.of_same rfl rfl rfl
  have q1 : Qs a0 a1 := by rw [ha1]; exact blockTicksPhase_sq n a0 trivial
  have sf0 : SlimeFreeS a0 := slime_qs q0 hsf
  have sf1 : SlimeFreeS a1 := slime_qs q1 sf0
  have P3h : X.Ph a3 a4 := by
    rw [ha4]; exact X.p3Ph n a3 hi3.1.toInv hi3.1.toInv.movedOK hl3 o4 (by rw [← ha4]; exact hso')
  -- the axis property of the block-event phase alone
  have hax2 : AxisStep d.axis a1 a2 := by
    intro id hge hlt hsrc
    have hs0 : a0.bes = s.bes := by rw [ha0]; rfl
    have hs1 : a1.bes.size = s.bes.size := by rw [q1.1, hs0]
    have hlt4 : id < a4.bes.size := by rw [P3h.size, ha3]; exact hlt
    have h4 := P3h.fld' id
    have e3 : a3.bes[id]! = a2.bes[id]! := by rw [ha3]; rfl
    have e2 : a2.bes[id]! = a2.bes[id] := getElem!_pos a2.bes id hlt
    have e4 : a4.bes[id]! = a4.bes[id] := getElem!_pos a4.bes id hlt4
    have := hax4 id (by omega) hlt4 (by rw [← e4, h4.2.2.2.1, e3, e2]; exact hsrc)
    rw [← e4, h4.2.2.1, e3, e2] at this
    exact this
  have be1 : SlimeFreeBE a1 := by
    have e : a1.bes = s.bes := by rw [q1.1, ha0]; rfl
    intro id hid; rw [e] at hid ⊢; exact hbe id hid
  obtain ⟨M, hM, A2, R2⟩ := hP2R n a1 d hi1 hl1 o2 (by rw [← ha2]; exact o3) (by rw [← ha2]; exact nz2) sf1 be1
    (by rw [← ha2]; exact hax2)
  refine ⟨M, hM, ?_, ?_, hi4, hl4, ?_⟩
  · intro k hk1 hk2
    have A0 : AcctK k 0 0 0 s a0 := acctK_view (by rw [ha0]; rfl)
    have A1 : AcctK k 0 0 0 a0 a1 := by
      have := p1K n a0 hi0.1 hl0 (by rw [ha0]; exact hso) (by rw [← ha1]; exact o2) (by rw [← ha1]; exact nz1) k
      rw [← ha1] at this; exact this
    have A3 : AcctK k 0 0 0 a2 a3 := acctK_view (by rw [ha3]; rfl)
    have A4 : AcctK k 0 0 1 a3 a4 := by
      have := p3K n a3 hi3.1 hl3 o4 (by rw [← ha4]; exact hso') (by rw [← ha4]; exact nz3) k
      rw [← ha4] at this; exact this
    have A2' : AcctK k (sumK k M) M.length 0 a1 a2 := by rw [ha2]; exact A2 k hk1 hk2
    have B1 := A0.comp A1 f0 f1.1
    have B2 := B1.comp A2' (frame_trans f0 f1) f2.1
    have B3 := B2.comp A3 (frame_trans (frame_trans f0 f1) f2) f3.1
    have B4 := B3.comp A4 (frame_trans (frame_trans (frame_trans f0 f1) f2) f3) f4.1
    exact B4.cast (by omega) (by omega) (by omega)
  · have r0 : RearOK d 0 s a0 := RearOK.of_real (fun p hp => Qs.real q0 hp)
    have r1 : RearOK d 0 a0 a1 := RearOK.of_real (fun p hp => Qs.real q1 hp)
    have r2 : RearOK d (ones M) a1 a2 := by
      refine RearOK.of_p2 (by rw [ha2]; exact A2 allT rfl rfl) ?_
      rw [ha2]; exact R2
    have r3 : RearOK d 0 a2 a3 := RearOK.of_real (fun p hp => by rw [ha3] at hp; exact hp)
    have r4 : RearOK d 0 a3 a4 := RearOK.of_real (fun p hp => P3h.real hp)
    have c1 := r0.comp r1 f0 f1.1
    have c2 := c1.comp r2 (frame_trans f0 f1) f2.1
    have c3 := c2.comp r3 (frame_trans (frame_trans f0 f1) f2) f3.1
    have c4 := c3.comp r4 (frame_trans (frame_trans (frame_trans f0 f1) f2) f3) f4.1
    have e : 0 + 0 + ones M + 0 + 0 = ones M := by omega
    rw [e] at c4; exact c4
  · exact frame_trans (frame_trans (frame_trans (frame_trans f0 f1) f2) f3) f4

theorem tick_stepRK (hP2R : P2R) (d : Dir) {s s' : St} (hw : WFI Inv3' s) (hs : StepNZT s s')
    (hsf : SlimeFreeS s) (hbe : SlimeFreeBE s) (hax : AxisStep d.axis s s') :
    ∃ M, MovesOK M ∧ (∀ k : BType → Bool, k .piston = true → k .stickyPiston = true → AcctK k (sumK k M) M.length 1 s s') ∧ RearOK d (ones M) s s' ∧
      WFI Inv3' s' ∧ Frame s s' := by
  obtain ⟨⟨hso, n, hrun, hso'⟩, hnz⟩ := hs
  have hrun : s' = ph3 n (mid (ph2 n (ph1 n (pre s)))) := hrun.symm
  obtain ⟨M, hM, A, R, hi, hl, f⟩ := tick_coreRK hP2R d (n := n) (s := s) (a0 := pre s)
    (a1 := ph1 n (pre s)) (a2 := ph2 n (ph1 n (pre s))) (a3 := mid (ph2 n (ph1 n (pre s))))
    (a4 := s') rfl rfl rfl rfl hrun hw.1 hso hso' hnz hsf hbe hax
  exact ⟨M, hM, A, R, ⟨hi, hl⟩, f⟩

theorem chainRK (hP2R : P2R) (d : Dir) : ∀ (T : Nat) {s s' : St}, WFI Inv3' s → SlimeFreeS s → SlimeFreeBE s →
    ReachAx d.axis T s s' →
    ∃ M, MovesOK M ∧ (∀ k : BType → Bool, k .piston = true → k .stickyPiston = true → AcctK k (sumK k M) M.length T s s') ∧ RearOK d (ones M) s s' ∧ Frame s s' := by
  intro T
  induction T with
  | zero =>
    intro s s' _ _ _ h
    have : s' = s := h
    subst this
    exact ⟨[], fun m hm => absurd hm (by simp), fun _ _ _ => acctK_view rfl,
      ⟨fun L _ => Nat.le_refl _, fun L _ _ => by simp [ones]⟩, frame_refl _⟩
  | succ k ih =>
    intro s s' hw hsf hbe ⟨m, hs, hax, hsfm, hbem, hr⟩
    obtain ⟨M1, hM1, A1, R1, hwm, f1⟩ := tick_stepRK hP2R d hw hs hsf hbe hax
    obtain ⟨M2, hM2, A2, R2, f2⟩ := ih hwm hsfm hbem hr
    refine ⟨M1 ++ M2, movesOK_append hM1 hM2, ?_, ?_, frame_trans f1 f2⟩
    · intro k hk1 hk2
      have := (A1 k hk1 hk2).comp (A2 k hk1 hk2) f1 f2.1
      rw [sumK_append, List.length_append]
      exact this.cast rfl rfl (Nat.add_comm _ _)
    · rw [ones_append]
      exact R1.comp R2 f1 f2.1


/-- MERGED TARGET (slime-free axis + density). -/
def SlimeFreeDensBound : Prop :=
  ∀ s T v d, ValidAx s T v d → ∀ L : List Pos, L.Nodup → (∀ p, s.world p ≠ .air → p ∈ L) →
    v.norm1 * (cntK allT L s.view + 12 * cntK pistonT L s.view + 11 * rearCnt L s.view d) ≤
      4 * cntK pistonT L s.view * T

theorem slimeFreeDensFrom (hP2R : P2R) : SlimeFreeDensBound := by
  intro s T v d ⟨hw, hT, _, _, hsf, hbe, ⟨k, hk⟩, s', hr, hobs⟩ L hL hLc
  obtain ⟨M, hM, A, R, f⟩ := chainRK hP2R d T hw hsf hbe hr
  obtain ⟨L0, hc⟩ := cover_exists f L hLc
  have cr : ∀ p, s.view.real p = true → p ∈ L := fun p hp => hLc p (real_nonair _ _ hp)
  have cr0 : ∀ p, s.view.real p = true → p ∈ L0 := fun p hp => hc.2.1 p (real_nonair _ _ hp)
  have cr0' : ∀ p, s'.view.real p = true → p ∈ L0 := fun p hp => cov_succ f hc p (real_nonair _ _ hp)
  have crK : ∀ kk, ∀ p, s.view.realK kk p = true → p ∈ L := fun kk p hp =>
    hLc p (real_nonair _ _ (realK_split hp).1)
  have crK0 : ∀ kk, ∀ p, s.view.realK kk p = true → p ∈ L0 := fun kk p hp =>
    hc.2.1 p (real_nonair _ _ (realK_split hp).1)
  have hsh := shv_of_obs hobs
  have hn1 : v.norm1 = k := by rw [hk]; exact norm1_axis d k
  have hcnt : cnt L0 s'.view = cnt L0 s.view := by
    have := (shift_statsK allT hsh ⟨0, 0, 0⟩ hc.1 (fun p hp => cr0 p (realK_split hp).1)
      (fun p hp => cr0' p (realK_split hp).1)).1
    rwa [cntK_all, cntK_all] at this
  have hR := R.2 L0 hc hcnt
  obtain ⟨hrc, hrs⟩ := rear_shift hsh d k hk hc.1 cr0 cr0'
  obtain ⟨a1, a2⟩ := bound_k allT (A allT rfl rfl) f hc hobs
  obtain ⟨b1, b2⟩ := bound_k pistonT (A pistonT rfl rfl) f hc hobs
  have hS := sumK_ones M hM
  have hQ : rearCnt L0 s.view d * k ≤ ones M := by
    have : ((rearCnt L0 s.view d * k : Nat) : Int) ≤ (ones M : Int) := by
      push_cast; omega
    exact_mod_cast this
  have i1 := (indepK allT s.view ⟨0,0,0⟩ hL hc.1 (crK allT) (crK0 allT)).1
  have i2 := (indepK pistonT s.view ⟨0,0,0⟩ hL hc.1 (crK pistonT) (crK0 pistonT)).1
  have i3 : rearCnt L s.view d = rearCnt L0 s.view d := rearCnt_indep d hL hc.1 cr cr0
  rw [← i1] at a1 a2
  rw [← i2] at b1 b2
  rw [hn1] at a1 b1 ⊢
  rw [i3]
  generalize cntK allT L s.view = C at *
  generalize cntK pistonT L s.view = n at *
  generalize rearCnt L0 s.view d = r at *
  generalize sumK allT M = Sa at *
  generalize sumK pistonT M = Sp at *
  generalize ones M = Q at *
  generalize M.length = P at *
  -- C k ≤ Sa, n k ≤ Sp, 3 (Sp + P) ≤ T n, Sa + 11 Q ≤ 12 P, r k ≤ Q
  have e1 : k * (C + 12 * n + 11 * r) = C * k + 12 * (n * k) + 11 * (r * k) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm k C, Nat.mul_left_comm k 12 n, Nat.mul_comm k n,
      Nat.mul_left_comm k 11 r, Nat.mul_comm k r]
  have e2 : 4 * n * T = 4 * (T * n) := by rw [Nat.mul_assoc, Nat.mul_comm n T]
  rw [e1, e2]
  omega

/-- MAIN (slime-free axis + density): |v|₁ (C + 12 n + 11 r) ≤ 4 n T. -/
theorem slimeFreeDensBound : SlimeFreeDensBound :=
  slimeFreeDensFrom (p2R_of slimeEv ⟨fun k st p b0 b1 s => rb_triggerEvent k st p b0 b1 s, trivial⟩)

/-- arithmetic: the bound only improves when pistons are replaced by non-pistons (n ≤ C − m). -/
theorem dens_mono (X C n m r T : Nat) (hn : n + m ≤ C)
    (hD : X * (C + 12 * n + 11 * r) ≤ 4 * n * T) : X * (13 * C - 12 * m + 11 * r) ≤ 4 * (C - m) * T := by
  obtain ⟨e, rfl⟩ : ∃ e, C = n + m + e := ⟨C - n - m, by omega⟩
  -- the e extra cells count as pistons: 12 e X ≤ 4 e T follows from 12 n X ≤ 4 n T (n > 0) or X = 0 (n = 0)
  have h3 : e * (12 * X) ≤ e * (4 * T) := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      have hle : X * e ≤ X * (0 + m + e + 12 * 0 + 11 * r) := Nat.mul_le_mul_left X (by omega)
      have hz : 4 * 0 * T = 0 := by simp
      have e1 : e * (12 * X) = 12 * (X * e) := by ac_rfl
      rw [e1]; omega
    · have h12 : n * (12 * X) ≤ n * (4 * T) := by
        have a : X * (n + m + e + 12 * n + 11 * r) = X * (n + m + e + 11 * r) + n * (12 * X) := by
          rw [show n + m + e + 12 * n + 11 * r = (n + m + e + 11 * r) + 12 * n by omega, Nat.mul_add]
          congr 1; ac_rfl
        have b : 4 * n * T = n * (4 * T) := by ac_rfl
        rw [a, b] at hD; omega
      exact Nat.mul_le_mul_left e (Nat.le_of_mul_le_mul_left h12 hpos)
  have a : X * (13 * (n + m + e) - 12 * m + 11 * r) = X * (n + m + e + 12 * n + 11 * r) + e * (12 * X) := by
    rw [show 13 * (n + m + e) - 12 * m + 11 * r = (n + m + e + 12 * n + 11 * r) + 12 * e by omega, Nat.mul_add]
    congr 1; ac_rfl
  have b : 4 * (n + m + e - m) * T = 4 * n * T + e * (4 * T) := by
    rw [show n + m + e - m = n + e by omega, Nat.mul_add, Nat.add_mul]; congr 1; ac_rfl
  rw [a, b]; omega

/-- COROLLARY: with at least m non-piston real blocks, |v|₁ (13 C − 12 m + 11 r) ≤ 4 (C − m) T.
    (m = 0: slimeFreeBound; r = 0, m = 1: powerBoundNP.) -/
theorem slimeFreeDensBound_m (s : St) (T : Nat) (v : Vec) (d : Dir) (hv : ValidAx s T v d) (L : List Pos)
    (hL : L.Nodup) (hc : ∀ p, s.world p ≠ .air → p ∈ L) (m : Nat)
    (hm : cntK pistonT L s.view + m ≤ cntK allT L s.view) :
    v.norm1 * (13 * cntK allT L s.view - 12 * m + 11 * rearCnt L s.view d) ≤ 4 * (cntK allT L s.view - m) * T :=
  dens_mono _ _ _ m _ T hm (slimeFreeDensBound s T v d hv L hL hc)

/-- ROW LEMMA (slime-free): a successful push by a piston that is the frontmost piston of its row (no piston
    ahead of it along d) moves only non-piston blocks; so if it moves anything, its row holds a non-piston
    real block. (Used to count non-pistons m in `slimeFreeDensBound_m`.) -/
theorem front_push_nonpiston (s : St) (p : Pos) (d : Dir) (r : RSt) (hsf : SlimeFree s)
    (h : resolve s p d true = some (true, r))
    (hfront : ∀ j : Int, 0 < j → pistonT (s.get (p.rel d j)).btype = false) :
    ∀ q ∈ r.toPush, Pushed (s.get q) = true ∧ pistonT (s.get q).btype = false ∧ ∃ j : Int, 0 < j ∧ q = p.rel d j := by
  intro q hq
  obtain ⟨k, -, hr⟩ := pushRayP s p d r hsf h
  have hP := ((resolve_facts s p d true r h).2.2.2.1 q hq).1
  rw [hr] at hq
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hq
  exact ⟨hP, hfront _ (by omega), _, by omega, rfl⟩

/-- WITH SLIME (any valid machine, slime/honey allowed): with at least m non-piston real blocks,
    |v|₁ (13 C − 12 m) ≤ 4 (C − m) T  (density bound rewritten; m = 1 is powerBoundNP). -/
theorem densityBound_m (s : St) (T : Nat) (v : Vec) (hv : ValidFMI Inv3' s T v) (L : List Pos)
    (hL : L.Nodup) (hc : ∀ p, s.world p ≠ .air → p ∈ L) (m : Nat)
    (hm : cntK pistonT L s.view + m ≤ cntK allT L s.view) :
    v.norm1 * (13 * cntK allT L s.view - 12 * m) ≤ 4 * (cntK allT L s.view - m) * T := by
  have h := dens_mono v.norm1 _ _ m 0 T hm (by simpa using densityBound3' s T v hv L hL hc)
  simpa using h

/-- FRONT PISTON, slime allowed: if no piston lies ahead of p along d (j > 0), a non-empty push by p moves the
    block directly in front of p, and it is a non-piston. (Slime may also drag pistons beside or behind p, so the
    slime-free row lemma `front_push_nonpiston` does not extend; this one gives m ≥ 1.) -/
theorem front_push_first (s : St) (p : Pos) (d : Dir) (r : RSt) (h : resolve s p d true = some (true, r))
    (hne : r.toPush ≠ []) (hfront : ∀ j : Int, 0 < j → pistonT (s.get (p.rel d j)).btype = false) :
    p.rel d ∈ r.toPush ∧ Pushed (s.get (p.rel d)) = true ∧ pistonT (s.get (p.rel d)).btype = false := by
  have hf := resolve_facts s p d true r h
  have hin : p.rel d ∈ r.toPush := by simpa using hf.2.2.2.2.1 hne
  exact ⟨hin, (hf.2.2.2.1 _ hin).1, by simpa using hfront 1 (by omega)⟩

end UM.Speed
#print axioms UM.Speed.slimeFreeDensBound
#print axioms UM.Speed.densityBound_m
#print axioms UM.Speed.front_push_first
#print axioms UM.Speed.front_push_nonpiston
#print axioms UM.Speed.slimeFreeDensBound_m
