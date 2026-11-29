/-
  UM.ModelFacts5 : moving-block lifetime and Myren's busy rule ("item 4", round-3 facts 26 + 28).
  Ingredients: phase 1 and 2 freeze block-entity progress (InvProg: `rp_ph1`, `rp_phase2`); phase 3 advances it by
  at most one and lands a block entity only at progress ≥ 2 (`Ph`, P3.lean); live block entities have
  progressO ≤ 1 at every phase boundary (`lowPhases`), so a `finalTick`ed one (progress = progressO = 2) is dead.
-/
import UM.ModelFacts4
import UM.Speed.InvProg
import UM.Speed.DensK3J

namespace UM.Facts5
open UM UM.Speed UM.Speed.X

/-- phase 3 is a `Ph` step (extracted from `p3Spec_mv`). -/
theorem ph3_Ph (n : Nat) (s : St) (hI : Inv s) (hM : MvOK s) (hoos : (ph3 n s).oos = none) : Ph s (ph3 n s) := by
  obtain ⟨hup, hnt, hnp, hms, hml, hlm, hto, -⟩ := hI
  let a : St := { s with tickingBE := true, tickers := s.tickers ++ s.pendingT, pendingT := [] }
  have hl : a.tickers = s.tickers := by
    show s.tickers ++ s.pendingT = s.tickers
    rw [hnp]; simp
  have AI : AInv a a.tickers := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hl]; exact hto.1
    · intro w₁ h1 w₂ h2 id e1 e2 e3
      rw [hl] at h1 h2
      exact hto.2 w₁ h1 w₂ h2 id e1 e2 e3
    · intro id hid hr hl'
      exact hlm id hid hr hl'
  have hrun : ((tickBlockEntities n).run s).2 =
      { ((forIn a.tickers [] (tbBody n)).run a).2 with
        tickers := ((forIn a.tickers [] (tbBody n)).run a).1, tickingBE := false } := rfl
  have hsum : ph3 n s = ((tickBlockEntities n).run s).2 := rfl
  rw [hsum, hrun] at hoos ⊢
  rcases loop_ph n a a.tickers AI hM a.tickers [] [] a rfl (Ph.refl a) (fun _ _ => rfl) with hP | hos
  · have hP' := hP.congr (c := { ((forIn a.tickers [] (tbBody n)).run a).2 with
        tickers := ((forIn a.tickers [] (tbBody n)).run a).1, tickingBE := false }) rfl rfl rfl rfl
    exact ⟨hP'.size, hP'.wr, hP'.bm, hP'.fld, hP'.c1, hP'.c2, hP'.c3⟩
  · exfalso
    have : ({ ((forIn a.tickers [] (tbBody n)).run a).2 with
        tickers := ((forIn a.tickers [] (tbBody n)).run a).1, tickingBE := false } : St).oos.isSome = true := hos
    rw [hoos] at this; cases this

/-- C28 (G). One game tick, from a valid state (Inv3', not handling) and in scope:
    (1) a block entity alive at the end of the tick advanced by at most one step: progress ≤ old + 1, and a block
        entity created during the tick ends it with progress ≤ 1;
    (2) a block entity that lands in phase 3 (alive after phase 2, dead at the end) existed at the start of the
        tick with progress ≥ 2: nothing lands in the tick it was created. -/
theorem c28_tick_law (n : Nat) (s : St) (hw : WFI Inv3' s) (ho : ((serverTick n).run s).2.oos = none) :
    let a := ph2 n (ph1 n (pre s))
    let s' := ph3 n (mid a)
    (∀ id, id < s'.bes.size → (s'.bes[id]!).removed = false →
      (id < s.bes.size → (s'.bes[id]!).progress ≤ (s.bes[id]!).progress + 1) ∧
      (s.bes.size ≤ id → (s'.bes[id]!).progress ≤ 1)) ∧
    (∀ id, id < a.bes.size → (a.bes[id]!).removed = false → (s'.bes[id]!).removed = true →
      id < s.bes.size ∧ 2 ≤ (s.bes[id]!).progress) := by
  intro a s'
  have hs' : s' = ((serverTick n).run s).2 := rfl
  rw [← hs'] at ho
  -- scope of the intermediate states
  have f1 : Frame (pre s) (ph1 n (pre s)) := frameSpec.1 n _
  have f2 : Frame (ph1 n (pre s)) a := frameSpec.2.1 n _
  have f3 : Frame (mid a) s' := frameSpec.2.2 n _
  have o3 : (mid a).oos = none := oos_back f3 ho
  have o2 : a.oos = none := o3
  have o1 : (ph1 n (pre s)).oos = none := oos_back f2 o2
  -- invariants
  have hI0 : Inv3' (pre s) := ⟨inv''_same hw.1.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hw.1.2⟩
  have hh1 : (ph1 n (pre s)).handling = true := by rw [handSpec.1]; rfl
  have hI1 : Inv3' (ph1 n (pre s)) := (invSpecI3' lowPhases hasLvPhases).1 n _ hI0 rfl o1
  have hI2 : Inv3' a := (invSpecI3' lowPhases hasLvPhases).2.1 n _ hI1 hh1 o2
  have hI3 : Inv3' (mid a) := ⟨inv''_same hI2.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hI2.2⟩
  have hlow : LowOK a := hI2.2.1
  have hP : Ph (mid a) s' := ph3_Ph n (mid a) hI3.1.toInv hI3.1.toInv.movedOK ho
  -- phases 1 and 2 freeze progress
  have hR : RP s a := rpx_trans _ _ _ (rpx_trans _ _ _ (rpx_same rfl) (rp_ph1 n (pre s))) (rp_phase2 n _)
  -- a block entity alive after phase 2 has its start progress (old) or 0 (new)
  have alive : ∀ id, id < a.bes.size → (a.bes[id]!).removed = false →
      (id < s.bes.size → (a.bes[id]!).progress = (s.bes[id]!).progress) ∧
      (s.bes.size ≤ id → (a.bes[id]!).progress = 0) := by
    intro id hid hr
    have hO := hlow id hid hr
    refine ⟨fun hold => ?_, fun hnew => ?_⟩
    · rcases hR.2.1 id hold with h | h
      · exact h.1
      · omega
    · rcases hR.2.2 id hnew hid with h | h
      · exact h.1
      · omega
  have hsize : s'.bes.size = a.bes.size := hP.size
  refine ⟨fun id hid hr => ?_, fun id hid hr hrm => ?_⟩
  · have hid' : id < a.bes.size := by rw [← hsize]; exact hid
    have hfl := hP.fld id hid'
    have hra : (a.bes[id]!).removed = false := by
      cases h : (a.bes[id]!).removed
      · rfl
      · have := hfl.2.2.2.2.2.2.2.1 h; rw [hr] at this; cases this
    have ⟨e1, e2⟩ := alive id hid' hra
    have hle : (s'.bes[id]!).progress ≤ (a.bes[id]!).progress + 1 := hfl.2.2.2.2.2.2.1
    exact ⟨fun hold => by rw [e1 hold] at hle; exact hle, fun hnew => by rw [e2 hnew] at hle; exact hle⟩
  · have hfl := hP.fld id hid
    have h2 : 2 ≤ (a.bes[id]!).progress := hfl.2.2.2.2.2.2.2.2 hr hrm
    have ⟨e1, e2⟩ := alive id hid hr
    by_cases hold : id < s.bes.size
    · exact ⟨hold, by rw [← e1 hold]; exact h2⟩
    · rw [e2 (by omega)] at h2; omega


/-- one in-scope tick keeps WFI Inv3'. -/
theorem wfi_tick (n : Nat) (s : St) (hw : WFI Inv3' s) (ho : ((serverTick n).run s).2.oos = none) :
    WFI Inv3' ((serverTick n).run s).2 := by
  have hs' : ((serverTick n).run s).2 = ph3 n (mid (ph2 n (ph1 n (pre s)))) := rfl
  rw [hs'] at ho ⊢
  have f2 : Frame (ph1 n (pre s)) (ph2 n (ph1 n (pre s))) := frameSpec.2.1 n _
  have f3 : Frame (mid (ph2 n (ph1 n (pre s)))) (ph3 n (mid (ph2 n (ph1 n (pre s))))) := frameSpec.2.2 n _
  have o2 : (ph2 n (ph1 n (pre s))).oos = none := oos_back f3 ho
  have o1 : (ph1 n (pre s)).oos = none := oos_back f2 o2
  have hI0 : Inv3' (pre s) := ⟨inv''_same hw.1.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hw.1.2⟩
  have hh1 : (ph1 n (pre s)).handling = true := by rw [handSpec.1]; rfl
  have hI1 := (invSpecI3' lowPhases hasLvPhases).1 n _ hI0 rfl o1
  have hI2 := (invSpecI3' lowPhases hasLvPhases).2.1 n _ hI1 hh1 o2
  have hI3 : Inv3' (mid (ph2 n (ph1 n (pre s)))) :=
    ⟨inv''_same hI2.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hI2.2⟩
  exact ⟨(invSpecI3' lowPhases hasLvPhases).2.2 n _ hI3 rfl ho, by rw [handSpec.2]; rfl⟩

/-- C28' (G). Lifetime: a block entity created during a tick and alive at its end does not land during the next
    tick either (it needs progress ≥ 2 at the start of the landing tick). With C28 (2), no block lands before the
    second tick after its push: a moving block stays in flight through ticks t and t+1. -/
theorem c28_no_early_landing (n1 n2 : Nat) (s : St) (hw : WFI Inv3' s)
    (ho1 : ((serverTick n1).run s).2.oos = none)
    (ho2 : ((serverTick n2).run ((serverTick n1).run s).2).2.oos = none) (id : Nat)
    (hnew : s.bes.size ≤ id) (hid : id < ((serverTick n1).run s).2.bes.size)
    (hlive : (((serverTick n1).run s).2.bes[id]!).removed = false) :
    let s1 := ((serverTick n1).run s).2
    let a2 := ph2 n2 (ph1 n2 (pre s1))
    ¬ (id < a2.bes.size ∧ (a2.bes[id]!).removed = false ∧ (ph3 n2 (mid a2)).bes[id]!.removed = true) := by
  intro s1 a2 ⟨h1, h2, h3⟩
  have law1 := (c28_tick_law n1 s hw ho1).1 id hid hlive
  have law2 := (c28_tick_law n2 s1 (wfi_tick n1 s hw ho1) ho2).2 id h1 h2 h3
  have h4 : (s1.bes[id]!).progress ≤ 1 := law1.2 hnew
  have h5 : 2 ≤ (s1.bes[id]!).progress := law2.2
  omega

/-- C26 (G, aggregate busy rule = Myren's three inequalities, on the full engine). For a valid flying machine with
    C real blocks, period T and displacement v there are S block moves in P pushes with
    S ≤ 12·P (push limit), C·|v|₁ ≤ S (every block travels |v|₁) and 3·(S + P) ≤ C·T (busy rule: each block is in
    flight for 3 ticks per move, each pusher for 3 ticks per push). -/
theorem c26_busy_aggregate (s : St) (T : Nat) (v : Vec) (hv : ValidFMI Inv'' s T v) :
    ∃ (L : List Pos) (S P : Nat), Cov L s s ∧ S ≤ 12 * P ∧ cnt L s.view * v.norm1 ≤ S ∧
      3 * (S + P) ≤ cnt L s.view * T := by
  obtain ⟨hw, -, ⟨Ls, hLs⟩, -, s', hr, hobs⟩ := hv
  obtain ⟨S, P, hSP, A, f⟩ := UM.Facts4.chainI'' T hw hr
  obtain ⟨L, hc⟩ := cover_exists f Ls hLs
  have hsh := shv_of_obs hobs
  let u : Vec := ⟨sgn v.x, sgn v.y, sgn v.z⟩
  have hu : u.unit := ⟨sgn_le _, sgn_le _, sgn_le _⟩
  have cr : ∀ p, s.view.real p = true → p ∈ L := fun p hp => hc.2.1 p (real_nonair _ _ hp)
  have cr' : ∀ p, s'.view.real p = true → p ∈ L := fun p hp => cov_succ f hc p (real_nonair _ _ hp)
  obtain ⟨e1, e2, e3⟩ := shift_stats hsh u hc.1 cr cr'
  obtain ⟨-, hq⟩ := A u L hu hc
  obtain ⟨q1, q2⟩ := hq e1
  have hdv : dv u v = (v.norm1 : Int) := dv_sign v
  rw [e2, hdv] at q1
  rw [e3] at q2
  refine ⟨L, S, P, ⟨hc.1, hc.2.1, fun p t => ?_⟩, hSP, ?_, ?_⟩
  · obtain ⟨new, h1, o, n', site, hm⟩ := t
    have : new = [] := by
      have := congrArg List.length h1; simp at this; exact this
    subst this; simp at hm
  · have : ((cnt L s.view * v.norm1 : Nat) : Int) ≤ (S : Int) := by push_cast; omega
    exact_mod_cast this
  · have h := q2; rw [Nat.mul_comm (cnt L s.view) T]; generalize T * cnt L s.view = X at h ⊢; omega

end UM.Facts5

#print axioms UM.Facts5.c28_tick_law
#print axioms UM.Facts5.c28_no_early_landing
#print axioms UM.Facts5.c26_busy_aggregate
