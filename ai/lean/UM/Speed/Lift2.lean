/-
  UM.Speed.Lift2 : piston-free rows force a slime / honey block in a neighbouring row AT THE START STATE, so
  m ≥ 2 at the start with no "blocks present at the tick start" assumption.

  Route: R = the row r0 + k·d (d = travel direction). If no neighbouring row of R holds a sticky block and R holds
  no piston, then over one tick R gains no real cell (`FrozenTick`, TRACKED engine hypothesis [H]: phase 1 and 3
  never create real cells [P: Qs.real, Ph.real]; in phase 2 a block of R moves only through a sticky neighbour
  [P: entry_row] or by a non-axis move; moves along the axis keep rows, so the two conditions persist).
  Then over the period real(R, s') ⊆ real(R, s); the end state is the start shifted by v = k·d, which maps R to R,
  so the finite set real(R, s) is shifted into itself, hence empty when v ≠ 0 [P: fin_shift]. So an active
  piston-free row has a sticky block in a neighbouring row already at s [P from FrozenTick], and with the row's own
  block that gives two different non-pistons at s, m ≥ 2 [P: many_lift with k = 0].
-/
import UM.Speed.SideRows

namespace UM.Speed
open UM

def InRow (r0 : Pos) (d : Dir) (q : Pos) : Prop := ∃ k : Int, q = r0.rel d k
def AdjRow (r0 : Pos) (d : Dir) (y : Pos) : Prop := ∃ e : Dir, e.axis ≠ d.axis ∧ InRow r0 d (y.rel e)

/-- no sticky block (world or carried) in a neighbouring row of R. -/
def NSR (r0 : Pos) (d : Dir) (s : St) : Prop :=
  ∀ y, s.view.real y = true → (s.view.blk y).isSticky = true → ¬ AdjRow r0 d y
/-- no piston (world or carried) in R. -/
def NoPisR (r0 : Pos) (d : Dir) (s : St) : Prop :=
  ∀ q, InRow r0 d q → s.view.real q = true → pistonT (s.view.blk q).btype = false

/-- [TRACKED HYPOTHESIS] one axis-only tick without 0-tick: if R has no sticky neighbour and no piston, the two
    conditions persist and R gains no real cell. -/
def FrozenTick (r0 : Pos) (d : Dir) : Prop :=
  ∀ s s', WFI Inv3' s → StepNZT s s' → AxisStep d.axis s s' → NSR r0 d s → NoPisR r0 d s →
    NSR r0 d s' ∧ NoPisR r0 d s' ∧ ∀ q, InRow r0 d q → s'.view.real q = true → s.view.real q = true

theorem frozen_chain (r0 : Pos) (d : Dir) (hF : FrozenTick r0 d) : ∀ (T : Nat) {s s' : St},
    WFI Inv3' s → UM.Facts3.ReachAx' d.axis T s s' → NSR r0 d s → NoPisR r0 d s →
    ∀ q, InRow r0 d q → s'.view.real q = true → s.view.real q = true := by
  intro T
  induction T with
  | zero => intro s s' _ h _ _; have : s' = s := h; subst this; exact fun _ _ h => h
  | succ k ih =>
    intro s s' hw ⟨m, hs, hax, hr⟩ hns hnp
    obtain ⟨⟨_, n, hrun, hmo⟩, _⟩ := id hs
    have hwm : WFI Inv3' m := by rw [← hrun]; exact UM.Facts5.wfi_tick n s hw (by rw [hrun]; exact hmo)
    obtain ⟨hns', hnp', hsub⟩ := hF s m hw hs hax hns hnp
    exact fun q hq hr' => hsub q hq (ih hwm hr hns' hnp' q hq hr')

theorem inRow_shift (r0 : Pos) (d : Dir) (k : Int) (q : Pos) (h : InRow r0 d q) :
    InRow r0 d (q.shift ⟨k * d.step.1, k * d.step.2.1, k * d.step.2.2⟩) := by
  obtain ⟨j, rfl⟩ := h
  refine ⟨j + k, ?_⟩
  rcases hs : d.step with ⟨dx, dy, dz⟩
  simp only [Pos.rel, Pos.shift, hs, Pos.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> rw [Int.add_mul, Int.add_assoc]

theorem adj_not_row (r0 : Pos) (d : Dir) (y : Pos) (ha : AdjRow r0 d y) : ¬ InRow r0 d y := by
  rintro ⟨k, rfl⟩
  obtain ⟨e, he, j, hj⟩ := ha
  have hx := congrArg Pos.x hj; have hy := congrArg Pos.y hj; have hz := congrArg Pos.z hj
  cases d <;> cases e <;> simp only [Pos.rel, Dir.step, Dir.axis] at hx hy hz he <;>
    first | omega | exact absurd rfl he

/-- STICKY NEIGHBOUR AT THE START [P from FrozenTick]: in a valid machine moving along d (v = k·d ≠ 0, axis-only
    ticks), a row R holding a real block and no piston has a real sticky block in a neighbouring row at s. -/
theorem pistonFreeRow_sticky (r0 : Pos) (d : Dir) (hF : FrozenTick r0 d) (s : St) (T : Nat) (k : Int)
    (hw : WFI Inv3' s) (L : List Pos) (hL : ∀ p, s.world p ≠ .air → p ∈ L)
    (s' : St) (hr : UM.Facts3.ReachAx' d.axis T s s')
    (hobs : Obs.Eq s'.obs (s.obs.shift ⟨k * d.step.1, k * d.step.2.1, k * d.step.2.2⟩)) (hk : k ≠ 0)
    (q0 : Pos) (hq0 : InRow r0 d q0) (hreal : s.view.real q0 = true) (hnp : NoPisR r0 d s) :
    ∃ y, s.view.real y = true ∧ (s.view.blk y).isSticky = true ∧ AdjRow r0 d y := by
  apply Classical.byContradiction; intro hno
  have hns : NSR r0 d s := fun y hy hst hadj => hno ⟨y, hy, hst, hadj⟩
  let v : Vec := ⟨k * d.step.1, k * d.step.2.1, k * d.step.2.2⟩
  have hv0 : v.norm1 ≠ 0 := by
    cases d <;> simp [v, Myren.V3.norm1, Dir.step] <;> omega
  have hsub := frozen_chain r0 d hF T hw hr hns hnp
  have hsh := shv_of_obs hobs
  have := fin_shift (fun q => InRow r0 d q ∧ s.view.real q = true) v hv0 L
    (fun q ⟨hq, hrq⟩ => by
      have hq' := inRow_shift r0 d k q hq
      refine ⟨hq', hsub _ hq' ?_⟩
      have e := real_shiftV hsh (q.shift v)
      rw [unshift_shiftP] at e
      rw [e]; exact hrq)
    (fun q hq => hL q (real_nonair _ _ hq.2)) q0
  exact this ⟨hq0, hreal⟩

theorem reachAx'_nzt (ax : Axis) : ∀ (T : Nat) {s s' : St}, UM.Facts3.ReachAx' ax T s s' → ReachNZT T s s' := by
  intro T
  induction T with
  | zero => intro s s' h; exact h
  | succ k ih => intro s s' ⟨m, hs, _, hr⟩; exact ⟨m, hs, ih hr⟩

/-- PISTON-FREE ROW ⇒ m ≥ 2 AT THE START [P from FrozenTick], no machine-block assumption:
    |v|₁ (13 C − 24) ≤ 4 (C − 2) T. -/
theorem pistonFreeRow_bound2 (r0 : Pos) (d : Dir) (hF : FrozenTick r0 d) (s : St) (T : Nat) (k : Int)
    (hv : ValidFMI Inv3' s T ⟨k * d.step.1, k * d.step.2.1, k * d.step.2.2⟩) (hk : k ≠ 0)
    (s' : St) (hr : UM.Facts3.ReachAx' d.axis T s s')
    (hobs : Obs.Eq s'.obs (s.obs.shift ⟨k * d.step.1, k * d.step.2.1, k * d.step.2.2⟩))
    (L : List Pos) (hLn : L.Nodup) (hcs : ∀ p, s.world p ≠ .air → p ∈ L) (hc : Cov L s s')
    (q0 : Pos) (hq0 : InRow r0 d q0) (hreal : s.view.real q0 = true) (hnp : NoPisR r0 d s) :
    (⟨k * d.step.1, k * d.step.2.1, k * d.step.2.2⟩ : Vec).norm1 * (13 * cntK allT L s.view - 12 * 2) ≤
      4 * (cntK allT L s.view - 2) * T := by
  obtain ⟨y, hy, hst, hadj⟩ := pistonFreeRow_sticky r0 d hF s T k hv.1 L hcs s' hr hobs hk q0 hq0 hreal hnp
  have hyq : y ≠ q0 := fun e => adj_not_row r0 d y hadj (e ▸ hq0)
  have hm := many_lift s s s' 0 T _ hv.1 rfl (by simpa using reachAx'_nzt d.axis T hr) hobs L hc [q0, y]
    (by simp [Ne.symm hyq])
    (fun x hx => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl
      · exact hcs _ (real_nonair _ _ hreal)
      · exact hcs _ (real_nonair _ _ hy))
    (fun x hx => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨hreal, hnp _ hq0 hreal⟩
      · exact ⟨hy, (sticky_np hst).1⟩)
  exact densityBound_m s T _ hv L hLn hcs 2 (by simpa using hm)

/-! ## FrozenTick from its phase-2 part (phases 1 and 3 proved) -/

/-- b's real cells were real in a with the same block type (positions fixed). -/
def BlkRefl (a b : St) : Prop :=
  ∀ q, b.view.real q = true → a.view.real q = true ∧ (a.view.blk q).btype = (b.view.blk q).btype

theorem blkRefl_trans {a b c : St} (h : BlkRefl a b) (k : BlkRefl b c) : BlkRefl a c := fun q hq =>
  let ⟨r1, t1⟩ := k q hq; let ⟨r2, t2⟩ := h q r1; ⟨r2, t2.trans t1⟩

theorem blkRefl_view {a b : St} (h : b.view = a.view) : BlkRefl a b := fun q hq => by
  rw [h] at hq ⊢; exact ⟨hq, rfl⟩

theorem cr_btype_real {x y : BS} (h : CR x y) (hy : realBS y = true) : x.btype = y.btype := by
  rcases h with rfl | ⟨he, -⟩ | ⟨-, rfl⟩
  · rfl
  · exact he
  · simp [realBS] at hy

theorem isSticky_btype (x : BS) : x.isSticky = (x.btype == .slime || x.btype == .honey) := by
  cases x <;> (try (rename_i sk _ _; cases sk)) <;> rfl

theorem sticky_of_btype {x y : BS} (h : x.btype = y.btype) : x.isSticky = y.isSticky := by
  rw [isSticky_btype, isSticky_btype, h]

theorem frozen_of_refl {r0 : Pos} {d : Dir} {a b : St} (h : BlkRefl a b) (hns : NSR r0 d a) (hnp : NoPisR r0 d a) :
    NSR r0 d b ∧ NoPisR r0 d b ∧ ∀ q, InRow r0 d q → b.view.real q = true → a.view.real q = true := by
  refine ⟨fun y hy hst hadj => ?_, fun q hq hr => ?_, fun q _ hr => (h q hr).1⟩
  · obtain ⟨ha, hbt⟩ := h y hy
    exact hns y ha (by rw [sticky_of_btype hbt]; exact hst) hadj
  · obtain ⟨ha, hbt⟩ := h q hr
    rw [← hbt]; exact hnp q hq ha

theorem blk_st_nm (s : St) (q : Pos) (h : (s.world q).isMoving = false) : s.view.blk q = s.world q := by
  unfold View.blk; simp only [St.view]; cases hw : s.world q <;> simp_all [BS.isMoving]

theorem real_st_nm (s : St) (q : Pos) (h : (s.world q).isMoving = false) : s.view.real q = realBS (s.world q) := by
  unfold View.real; simp only [St.view]; cases hw : s.world q <;> simp_all [BS.isMoving]

theorem mv_cases {b : BS} (h : b.isMoving = true) : ∃ sk f, b = .moving sk f := by
  cases b <;> simp_all [BS.isMoving]

theorem blk_st_mv (s : St) (q : Pos) (sk : Bool) (f : Dir) (hw : s.world q = .moving sk f) (be : BE)
    (hb : s.beAt q = some be) : s.view.blk q = be.moved := by
  simp [View.blk, St.view, hw, hb, BE.v]

theorem real_st_mv_none (s : St) (q : Pos) (sk : Bool) (f : Dir) (hw : s.world q = .moving sk f)
    (hb : s.beAt q = none) : s.view.real q = false := by
  simp [View.real, St.view, hw, hb]

/-- PHASE 1 [P]: a quiet phase reflects real cells and their block types. -/
theorem qs_blkRefl {a b : St} (h : Qs a b) : BlkRefl a b := by
  intro q hq
  refine ⟨Qs.real h hq, ?_⟩
  by_cases hm : (b.world q).isMoving = true
  · have hw := Qs.moving h hm
    have hbe := h.2.1 q
    unfold View.blk; simp only [St.view, hw, hbe]
  · have hm' : (b.world q).isMoving = false := by simpa using hm
    have hma : (a.world q).isMoving = false := by rw [CR_isMoving (h.2.2 q)]; exact hm'
    rw [blk_st_nm a q hma, blk_st_nm b q hm']
    have hr : realBS (b.world q) = true := by rw [← real_st_nm b q hm']; exact hq
    exact cr_btype_real (h.2.2 q) hr

/-- PHASE 3 [P]: the block-entity phase (landings) reflects real cells and their block types. -/
theorem ph_blkRefl {a b : St} (h : X.Ph a b) (hI : Inv a) : BlkRefl a b := by
  intro q hq
  refine ⟨h.real hq, ?_⟩
  by_cases hm : (b.world q).isMoving = true
  · have hw : a.world q = b.world q := h.c1 q hm
    -- the live block entity at q is the same one, with the same moved block
    have hbe : ∀ be, b.beAt q = some be → ∃ be', a.beAt q = some be' ∧ be'.moved = be.moved := by
      intro be hb
      unfold St.beAt at hb
      split at hb
      · rename_i id hmap
        split at hb
        · cases hb
        · rename_i hlive
          simp only [Option.some.injEq] at hb; subst hb
          have hmapA : a.beMap q = some id := by
            rcases h.bm q with e | ⟨e, -⟩
            · rw [← e]; exact hmap
            · rw [e] at hmap; cases hmap
          have hid := hI.mapSize q id hmapA
          have hf := h.fld id hid
          have hl : (a.bes[id]!).removed = false := by
            cases e : (a.bes[id]!).removed
            · rfl
            · have := hf.2.2.2.2.2.2.2.1 e; simp_all
          exact ⟨a.bes[id]!, by simp [St.beAt, hmapA, hl], hf.2.1.symm⟩
      · cases hb
    obtain ⟨sk, f, hbw⟩ := mv_cases hm
    have haw : a.world q = .moving sk f := by rw [hw, hbw]
    cases hbb : b.beAt q with
    | none => rw [real_st_mv_none b q sk f hbw hbb] at hq; cases hq
    | some be =>
      obtain ⟨be', ha, hmv⟩ := hbe be hbb
      rw [blk_st_mv a q sk f haw be' ha, blk_st_mv b q sk f hbw be hbb, hmv]
  · have hm' : (b.world q).isMoving = false := by simpa using hm
    rw [blk_st_nm b q hm']
    have hr : realBS (b.world q) = true := by rw [← real_st_nm b q hm']; exact hq
    by_cases hma : (a.world q).isMoving = true
    · rcases h.c3 q hma with e | ⟨id, hmap, hlive, -, hcr, -⟩
      · rw [e] at hm'; rw [hm'] at hma; cases hma
      · have hba : a.beAt q = some (a.bes[id]!) := by simp [St.beAt, hmap, hlive]
        obtain ⟨sk, f, haw⟩ := mv_cases hma
        rw [blk_st_mv a q sk f haw _ hba]
        exact cr_btype_real hcr hr
    · have hma' : (a.world q).isMoving = false := by simpa using hma
      rw [blk_st_nm a q hma']
      exact cr_btype_real (h.c2 q hma') hr

/-- [TRACKED HYPOTHESIS, phase 2 only] the block-event phase without 0-tick and with axis-only moves: if R has no
    sticky neighbour and no piston, both persist and R gains no real cell. -/
def FrozenPh2 (r0 : Pos) (d : Dir) : Prop :=
  ∀ n (a : St), Inv3' a → a.handling = true → a.oos = none → (ph2 n a).oos = none → NZ a (ph2 n a) →
    AxisStep d.axis a (ph2 n a) → NSR r0 d a → NoPisR r0 d a →
    NSR r0 d (ph2 n a) ∧ NoPisR r0 d (ph2 n a) ∧
      ∀ q, InRow r0 d q → (ph2 n a).view.real q = true → a.view.real q = true

/-- FrozenTick from its phase-2 part [P from FrozenPh2]. -/
theorem frozenTick_of (r0 : Pos) (d : Dir) (h2 : FrozenPh2 r0 d) : FrozenTick r0 d := by
  intro s s' hw hs hax hns hnp
  obtain ⟨⟨hso, n, hrun, hso'⟩, hnz⟩ := hs
  have hrun' : s' = ph3 n (mid (ph2 n (ph1 n (pre s)))) := hrun.symm
  subst hrun'
  generalize ha1 : ph1 n (pre s) = a1 at *
  generalize ha2 : ph2 n a1 = a2 at *
  have f1 : Frame (pre s) a1 := by rw [← ha1]; exact frameSpec.1 n _
  have f2 : Frame a1 a2 := by rw [← ha2]; exact frameSpec.2.1 n _
  have f3 : Frame (mid a2) (ph3 n (mid a2)) := frameSpec.2.2 n _
  have o3 : (mid a2).oos = none := oos_back f3 hso'
  have o2 : a2.oos = none := o3
  have o1 : a1.oos = none := oos_back f2 o2
  have hI0 : Inv3' (pre s) := ⟨inv''_same hw.1.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hw.1.2⟩
  have hh1 : a1.handling = true := by rw [← ha1, handSpec.1]; rfl
  have hI1 : Inv3' a1 := by rw [← ha1]; exact (invSpecI3' lowPhases hasLvPhases).1 n _ hI0 rfl (by rw [ha1]; exact o1)
  have hI2 : Inv3' a2 := by rw [← ha2]; exact (invSpecI3' lowPhases hasLvPhases).2.1 n _ hI1 hh1 (by rw [ha2]; exact o2)
  have hI3 : Inv3' (mid a2) := ⟨inv''_same hI2.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hI2.2⟩
  have z1 := zt_mono f1.1; have z2 := zt_mono f2.1; have z3 := zt_mono f3.1
  have zpre : zeroTicks (pre s) = zeroTicks s := rfl
  have zmid : zeroTicks (mid a2) = zeroTicks a2 := rfl
  have nz2 : NZ a1 a2 := by unfold NZ; omega
  have P3h : X.Ph (mid a2) (ph3 n (mid a2)) := X.p3Ph n (mid a2) hI3.1.toInv hI3.1.toInv.movedOK rfl o3 hso'
  -- the axis property of the block-event phase alone (as in tick_coreR)
  have hax2 : AxisStep d.axis a1 a2 := by
    intro id hge hlt hsrc
    have hs1 : a1.bes.size = s.bes.size := by
      have q1 : Qs (pre s) a1 := by rw [← ha1]; exact blockTicksPhase_sq n (pre s) trivial
      rw [q1.1]; rfl
    have hlt4 : id < (ph3 n (mid a2)).bes.size := by rw [P3h.size]; exact hlt
    have h4 := P3h.fld' id
    have e3 : (mid a2).bes[id]! = a2.bes[id]! := rfl
    have e2 : a2.bes[id]! = a2.bes[id] := getElem!_pos a2.bes id hlt
    have e4 : (ph3 n (mid a2)).bes[id]! = (ph3 n (mid a2)).bes[id] := getElem!_pos _ id hlt4
    have := hax id (by omega) hlt4 (by rw [← e4, h4.2.2.2.1, e3, e2]; exact hsrc)
    rw [← e4, h4.2.2.1, e3, e2] at this
    exact this
  -- phase 1
  have q1 : Qs (pre s) a1 := by rw [← ha1]; exact blockTicksPhase_sq n (pre s) trivial
  have R0 : BlkRefl s (pre s) := blkRefl_view rfl
  have R1 : BlkRefl (pre s) a1 := qs_blkRefl q1
  obtain ⟨ns1, np1, -⟩ := frozen_of_refl (blkRefl_trans R0 R1) hns hnp
  -- phase 2
  obtain ⟨ns2, np2, sub2⟩ := h2 n a1 hI1 hh1 o1 (by rw [ha2]; exact o2) (by rw [ha2]; exact nz2)
    (by rw [ha2]; exact hax2) ns1 np1
  rw [ha2] at ns2 np2 sub2
  -- phase 3
  have R3 : BlkRefl a2 (ph3 n (mid a2)) := blkRefl_trans (b := mid a2) (blkRefl_view rfl) (ph_blkRefl P3h hI3.1.toInv)
  obtain ⟨ns3, np3, sub3⟩ := frozen_of_refl R3 ns2 np2
  refine ⟨ns3, np3, fun q hq hr => ?_⟩
  exact (blkRefl_trans R0 R1 q (sub2 q hq (sub3 q hq hr))).1

end UM.Speed
#print axioms UM.Speed.frozenTick_of
#print axioms UM.Speed.pistonFreeRow_sticky
#print axioms UM.Speed.pistonFreeRow_bound2
