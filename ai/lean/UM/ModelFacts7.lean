/-
  UM.ModelFacts7 : Myren's busy rule, per piston cell (round-3 fact 26), at tick boundaries.
  A cell that stops being a retracted piston during tick t (it extends, retracts or is pushed) is not a retracted
  piston at the end of tick t+1 either: it can only become one again by the landing of a moving block of progress
  ≥ 2, which needs a block entity created in tick t or later to be two ticks old.
  New engine invariants: InvRet (`rr_phase2`: no retracted piston appears in phase 2 without a 0-tick) and InvLive
  (`rlv_*`: block entities are never revived and keep `hasLevel`).
-/
import UM.ModelFacts5
import UM.Speed.InvLive

namespace UM.Facts7
open UM UM.Speed UM.Speed.X UM.Facts5

theorem cr_ret {x y : BS} (h : CR x y) (hy : retB y = true) : x = y := by
  rcases h with h | ⟨h1, h2⟩ | ⟨-, rfl⟩
  · exact h
  · exfalso
    cases y <;> simp [retB] at hy
    rename_i sk f e
    cases sk <;> rcases h2 with h2 | h2 | h2 | h2 <;> rw [h1] at h2 <;> simp [BS.btype] at h2
  · simp [retB] at hy

theorem retB_moving {b : BS} (h : b.isMoving = true) : retB b = false := by
  cases b <;> simp_all [BS.isMoving, retB]

theorem zt_frame {a b : St} (h : Frame a b) : zeroTicks a ≤ zeroTicks b := zt_ext h.1

/-- C26 (G). Busy rule per piston cell. From a valid state s₀, two in-scope game ticks s₀ → s₁ → s₂, the second without
    a 0-tick placement: if the cell p holds a retracted piston in s₀ but not in s₁, then it does not hold one in s₂.
    So once a piston has left its retracted state (by extending, retracting or being pushed) it cannot extend again
    from a retracted state before the event phase of tick t+3: two such extensions are ≥ 3 ticks apart. -/
theorem c26_busy_cell (n1 n2 : Nat) (s0 : St) (hw : WFI Inv3' s0)
    (ho1 : ((serverTick n1).run s0).2.oos = none)
    (ho2 : ((serverTick n2).run ((serverTick n1).run s0).2).2.oos = none)
    (hnz : zeroTicks ((serverTick n2).run ((serverTick n1).run s0).2).2 = zeroTicks ((serverTick n1).run s0).2)
    (p : Pos) (h0 : retB (s0.world p) = true) (h1 : retB (((serverTick n1).run s0).2.world p) = false) :
    retB (((serverTick n2).run ((serverTick n1).run s0).2).2.world p) = false := by
  -- names for the states
  generalize hs1 : ((serverTick n1).run s0).2 = s1 at ho2 hnz h1 ⊢
  have e1 : ph3 n1 (mid (ph2 n1 (ph1 n1 (pre s0)))) = s1 := hs1
  have hw1 : WFI Inv3' s1 := hs1 ▸ wfi_tick n1 s0 hw ho1
  have hs2 : ((serverTick n2).run s1).2 = ph3 n2 (mid (ph2 n2 (ph1 n2 (pre s1)))) := rfl
  rw [hs2] at ho2 hnz ⊢
  generalize ha : ph2 n2 (ph1 n2 (pre s1)) = a at ho2 hnz ⊢
  -- frames and scope
  have f1 : Frame (pre s1) (ph1 n2 (pre s1)) := frameSpec.1 n2 _
  have f2 : Frame (ph1 n2 (pre s1)) a := ha ▸ frameSpec.2.1 n2 _
  have f3 : Frame (mid a) (ph3 n2 (mid a)) := frameSpec.2.2 n2 _
  have o3 : (mid a).oos = none := oos_back f3 ho2
  have o2 : a.oos = none := o3
  have o1 : (ph1 n2 (pre s1)).oos = none := oos_back f2 o2
  -- invariants in tick 2
  have hI0 : Inv3' (pre s1) := ⟨inv''_same hw1.1.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hw1.1.2⟩
  have hh1 : (ph1 n2 (pre s1)).handling = true := by rw [handSpec.1]; rfl
  have hI1 : Inv3' (ph1 n2 (pre s1)) := (invSpecI3' lowPhases hasLvPhases).1 n2 _ hI0 rfl o1
  have hI2 : Inv3' a := ha ▸ (invSpecI3' lowPhases hasLvPhases).2.1 n2 _ hI1 hh1 (ha ▸ o2)
  have hI3 : Inv3' (mid a) := ⟨inv''_same hI2.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hI2.2⟩
  -- phase 1: no retracted piston appears
  have q1 : retB ((ph1 n2 (pre s1)).world p) = false := by
    cases hb : retB ((ph1 n2 (pre s1)).world p)
    · rfl
    · have := cr_ret ((UM.Speed.blockTicksPhase_sq n2 (pre s1) trivial).2.2 p) hb
      have h1' : retB ((ph1 n2 (pre s1)).world p) = false := by
        rw [show (ph1 n2 (pre s1)).world p = (pre s1).world p from this.symm]; exact h1
      rw [hb] at h1'; cases h1'
  -- phase 2: no retracted piston appears (no 0-tick)
  have z1 := zt_frame f1; have z2 := zt_frame f2; have z3 := zt_frame f3
  have zpre : zeroTicks (pre s1) = zeroTicks s1 := rfl
  have zmid : zeroTicks (mid a) = zeroTicks a := rfl
  have q2 : retB (a.world p) = false := by
    cases hb : retB (a.world p)
    · rfl
    · have hR := (rr_phase2 n2 (ph1 n2 (pre s1))).2 p
      rw [ha] at hR
      rcases hR hb with h | h
      · rw [q1] at h; cases h
      · exfalso; apply h; omega
  -- phase 3: only a landing of progress ≥ 2 can create it
  cases hb : retB ((ph3 n2 (mid a)).world p)
  · rfl
  exfalso
  have hP := ph3_Ph n2 (mid a) hI3.1.toInv hI3.1.toInv.movedOK ho2
  have hma : (mid a).world p = a.world p := rfl
  by_cases hm : ((mid a).world p).isMoving = true
  · rcases hP.c3 p hm with h | ⟨id, hmap, hlive, hprog, -, -⟩
    · rw [h, hma] at hb; rw [q2] at hb; cases hb
    · -- the landing block entity
      have hmapA : a.beMap p = some id := hmap
      have hliveA : (a.bes[id]!).removed = false := hlive
      have hprogA : 2 ≤ (a.bes[id]!).progress := hprog
      have hidA : id < a.bes.size := hI2.1.toInv.mapSize p id hmapA
      have hposA : (a.bes[id]!).pos = p := (hI2.1.toInv.mapLive p id hmapA hliveA).1
      have hlvA : (a.bes[id]!).hasLevel = true := hI2.2.2 p id hmapA hliveA
      -- progress frozen in phases 1-2: the block entity is older than tick 2, with progress ≥ 2 at s1
      have hR : RP s1 a := ha ▸ rpx_trans _ _ _ (rpx_trans _ _ _ (rpx_same rfl) (rp_ph1 n2 (pre s1))) (rp_phase2 n2 _)
      have hO := hI2.2.1 id hidA hliveA
      have hold : id < s1.bes.size := Classical.byContradiction fun hnew => by
        rcases hR.2.2 id (by omega) hidA with h | h
        · omega
        · omega
      have hp1 : 2 ≤ (s1.bes[id]!).progress := by
        rcases hR.2.1 id hold with h | h
        · rw [← h.1]; exact hprogA
        · omega
      -- alive and leveled at s1 (never revived, hasLevel fixed)
      have hL : RLv s1 a := ha ▸ rlv_trans _ _ _ (rlv_trans _ _ _ (rlv_same rfl) (rlv_ph1' n2 (pre s1))) (rlv_phase2' n2 _)
      have hlive1 : (s1.bes[id]!).removed = false := by
        cases h : (s1.bes[id]!).removed
        · rfl
        · have := (hL.2 id hold).1 h; rw [hliveA] at this; cases this
      have hlv1 : (s1.bes[id]!).hasLevel = true := by rw [← (hL.2 id hold).2]; exact hlvA
      -- tick 1: a block entity created in tick 1 ends it with progress ≤ 1, so it is older than tick 1
      have law1 := (c28_tick_law n1 s0 hw ho1).1 id (by rw [e1]; exact hold) (by rw [e1]; exact hlive1)
      have hold0 : id < s0.bes.size := Classical.byContradiction fun hnew => by
        have := law1.2 (by omega)
        rw [e1] at this; omega
      -- tick 1 keeps liveness, hasLevel and position
      have hL1 : RLv s0 s1 := e1 ▸ show RLv s0 (ph3 n1 (mid (ph2 n1 (ph1 n1 (pre s0))))) from
        rlv_trans _ _ _ (rlv_trans _ _ _ (rlv_trans _ _ _ (rlv_same rfl) (rlv_ph1' n1 (pre s0))) (rlv_phase2' n1 _))
          (rlv_trans _ _ _ (rlv_same rfl) (rlv_ph3' n1 (mid (ph2 n1 (ph1 n1 (pre s0))))))
      have hlive0 : (s0.bes[id]!).removed = false := by
        cases h : (s0.bes[id]!).removed
        · rfl
        · have := (hL1.2 id hold0).1 h; rw [hlive1] at this; cases this
      have hlv0 : (s0.bes[id]!).hasLevel = true := by rw [← (hL1.2 id hold0).2]; exact hlv1
      have hB : RB s0 a := by
        have t1 : RB s0 s1 := e1 ▸ show RB s0 (ph3 n1 (mid (ph2 n1 (ph1 n1 (pre s0))))) from
          rbx_trans _ _ _ (rbx_trans _ _ _ (rbx_trans _ _ _ (rbx_same rfl) (rb_ph1 n1 (pre s0))) (rb_phase2 n1 _))
            (rbx_trans _ _ _ (rbx_same rfl) (rb_ph3 n1 (mid (ph2 n1 (ph1 n1 (pre s0))))))
        exact rbx_trans _ _ _ t1 (ha ▸ rbx_trans _ _ _ (rbx_same rfl) (rbx_trans _ _ _ (rb_ph1 n2 (pre s1)) (rb_phase2 n2 _)))
      have hpos0 : (s0.bes[id]!).pos = p := by rw [← hposA]; exact ((hB.2 id hold0).1).symm
      -- in s0 the block entity is mapped at p, so p was moving: contradiction
      have hI := hw.1.1.toInv
      have hmap0 := hI.liveMapped id hold0 hlive0 hlv0
      rw [hpos0] at hmap0
      have hmv := (hI.mapLive p id hmap0 hlive0).2.1
      rw [retB_moving hmv] at h0; cases h0
  · have hc := cr_ret (hP.c2 p (by simpa using hm)) hb
    rw [hma] at hc; rw [hc] at q2; rw [q2] at hb; cases hb

end UM.Facts7

#print axioms UM.Facts7.c26_busy_cell
