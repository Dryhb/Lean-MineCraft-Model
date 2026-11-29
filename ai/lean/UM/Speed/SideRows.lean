/-
  UM.Speed.SideRows : rows without a piston force two non-piston blocks (slime allowed).

  `pistonFreeRow_two` [P]: when a resolve moves a block q lying off the pusher's push line, and q is not a piston
  (e.g. q's row holds no piston), the world holds two DIFFERENT non-piston real blocks at that moment: q itself and a
  slime / honey block y in a neighbouring row (entry rule).
  Bound: with m ≥ 2 non-pistons, |v|₁ (13 C − 24) ≤ 4 (C − 2) T (`densityBound_m`, m = 2) [P].
  Lifting "two non-pistons at the event" to "m ≥ 2 at the start of the period" is [H] (needs: phase 2 creates no new
  non-moving real cell without a 0-tick, and non-piston counts are constant at tick boundaries).
-/
import UM.Speed.Entry
import UM.ModelFacts4

namespace UM.Speed
open UM

theorem perp_not_back (y : Pos) (d pd : Dir) (k : Int) (hd : d.axis ≠ pd.axis) : (y.rel d).rel pd k ≠ y := by
  intro h
  have hx := congrArg Pos.x h; have hy := congrArg Pos.y h; have hz := congrArg Pos.z h
  cases d <;> cases pd <;> simp only [Pos.rel, Dir.step, Dir.axis] at hx hy hz hd <;>
    first | omega | exact absurd rfl hd

theorem sticky_np {b : BS} (h : b.isSticky = true) : pistonT b.btype = false ∧ b.isAir = false := by
  cases b <;> simp_all [BS.isSticky, pistonT, BS.btype, BS.isAir]

/-- TWO NON-PISTONS [P]: a non-piston block q moved off the pusher's push line comes with a different sticky block y
    (in a neighbouring row of q's row); both are real non-piston blocks of the world at that moment. -/
theorem pistonFreeRow_two (s : St) (p : Pos) (dir : Dir) (e : Bool) (r : RSt)
    (h : resolve s p dir e = some (true, r)) (q : Pos) (hq : q ∈ r.toPush)
    (hoff : ¬ OnL (RCtx.mk' p dir e) (if e then p.rel dir else p.rel dir 2) q)
    (hqnp : pistonT (s.get q).btype = false) :
    ∃ y, y ≠ q ∧ pistonT (s.get y).btype = false ∧ (s.get y).isSticky = true ∧
      pistonT (s.get q).btype = false ∧ Speed.Pushed (s.get q) = true := by
  obtain ⟨y, hy, d, hd, k, hk⟩ := entry_row s p dir e true r h q hq hoff
  refine ⟨y, ?_, (sticky_np hy).1, hy, hqnp, ((resolve_facts s p dir e r h).2.2.2.1 q hq).1⟩
  intro hyq
  exact perp_not_back y d _ k hd (by rw [← hk, hyq])

/-- the bound once m ≥ 2 non-pistons are known [P] (density bound, m = 2). -/
theorem twoNonPiston_bound (s : St) (T : Nat) (v : Vec) (hv : ValidFMI Inv3' s T v) (L : List Pos)
    (hL : L.Nodup) (hc : ∀ p, s.world p ≠ .air → p ∈ L)
    (hm : cntK pistonT L s.view + 2 ≤ cntK allT L s.view) :
    v.norm1 * (13 * cntK allT L s.view - 12 * 2) ≤ 4 * (cntK allT L s.view - 2) * T :=
  densityBound_m s T v hv L hL hc 2 hm

/-! ## Lifting: non-piston counts are constant at tick boundaries of a period -/

theorem wfi_reach3 : ∀ (T : Nat) {s s' : St}, WFI Inv3' s → ReachNZT T s s' → WFI Inv3' s' := by
  intro T; induction T with
  | zero => intro s s' hw h; have : s' = s := h; subst this; exact hw
  | succ k ih =>
    intro s s' hw ⟨m, hs, hr⟩
    obtain ⟨⟨_, n, hrun, hmo⟩, _⟩ := hs
    have hwm : WFI Inv3' m := by rw [← hrun]; exact UM.Facts5.wfi_tick n s hw (by rw [hrun]; exact hmo)
    exact ih hwm hr

theorem chain3 (T : Nat) {s s' : St} (hw : WFI Inv3' s) (hr : ReachNZT T s s') :
    ∃ M, MovesOK M ∧ (∀ k : BType → Bool, k .piston = true → k .stickyPiston = true →
      AcctK k (sumK k M) M.length T s s') ∧ Frame s s' := by
  obtain ⟨M, hM, A, f⟩ := chainK3' frameSpec (invSpecI3' lowPhases hasLvPhases) handSpec p1K
    (p2K3'_of lowEvent') p3K T hw hr
  exact ⟨M, hM, fun k h1 h2 => A k h1 h2, f⟩

/-- CONSERVATION [P]: at every tick boundary m of a period run s → m → s' (s' = s shifted by v), the number of
    real blocks and the number of pistons (on a cover of the whole run) are those of s. -/
theorem counts_const (s m s' : St) (k T : Nat) (v : Vec) (hw : WFI Inv3' s) (h1 : ReachNZT k s m)
    (h2 : ReachNZT (T - k) m s') (hobs : Obs.Eq s'.obs (s.obs.shift v)) (L : List Pos) (hc : Cov L s s')
    (kk : BType → Bool) (hk1 : kk .piston = true) (hk2 : kk .stickyPiston = true) :
    cntK kk L m.view = cntK kk L s.view := by
  have hwm := wfi_reach3 k hw h1
  obtain ⟨M1, -, A1, f1⟩ := chain3 k hw h1
  obtain ⟨M2, -, A2, f2⟩ := chain3 (T - k) hwm h2
  obtain ⟨c1, c2⟩ := cov_split hc f1 f2
  have a1 := ((A1 kk hk1 hk2) UM.Facts4.u0 L UM.Facts4.u0_unit c1).1
  have a2 := ((A2 kk hk1 hk2) UM.Facts4.u0 L UM.Facts4.u0_unit c2).1
  have f := frame_trans f1 f2
  have cr : ∀ p, s.view.realK kk p = true → p ∈ L := fun p hp => hc.2.1 p (real_nonair _ _ (realK_split hp).1)
  have cr' : ∀ p, s'.view.realK kk p = true → p ∈ L := fun p hp => cov_succ f hc p (real_nonair _ _ (realK_split hp).1)
  have hend := (shift_statsK kk (shv_of_obs hobs) UM.Facts4.u0 hc.1 cr cr').1
  omega

theorem filter_split_len {α} (L : List α) (P Q : α → Bool) (hPQ : ∀ x, P x = true → Q x = true) :
    (L.filter Q).length = (L.filter P).length + (L.filter fun x => Q x && !P x).length := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    by_cases hp : P a = true
    · simp [List.filter_cons, hp, hPQ a hp]; omega
    · by_cases hq : Q a = true
      · simp [List.filter_cons, hp, hq]; omega
      · simp [List.filter_cons, hp, hq]; omega

/-- LIFT [P]: two different real non-piston cells at a tick boundary m of the period give m ≥ 2 at the start. -/
theorem two_lift (s m s' : St) (k T : Nat) (v : Vec) (hw : WFI Inv3' s) (h1 : ReachNZT k s m)
    (h2 : ReachNZT (T - k) m s') (hobs : Obs.Eq s'.obs (s.obs.shift v)) (L : List Pos) (hc : Cov L s s')
    (q y : Pos) (hqy : q ≠ y) (hqL : q ∈ L) (hyL : y ∈ L)
    (hq : m.view.real q = true ∧ pistonT (m.view.blk q).btype = false)
    (hy : m.view.real y = true ∧ pistonT (m.view.blk y).btype = false) :
    cntK pistonT L s.view + 2 ≤ cntK allT L s.view := by
  have eA := counts_const s m s' k T v hw h1 h2 hobs L hc allT rfl rfl
  have eP := counts_const s m s' k T v hw h1 h2 hobs L hc pistonT rfl rfl
  rw [← eA, ← eP]
  unfold cntK
  rw [filter_split_len L (m.view.realK pistonT) (m.view.realK allT)
    (fun x hx => by simp [View.realK, allT] at hx ⊢; exact hx.1)]
  have h2' : 2 ≤ (L.filter fun x => m.view.realK allT x && !m.view.realK pistonT x).length := by
    have hnd : [q, y].Nodup := by simp [hqy]
    have := UM.Facts6.nodup_len_le [q, y] (L.filter fun x => m.view.realK allT x && !m.view.realK pistonT x) hnd (fun x hx => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with hx | hx <;> subst hx
      · exact List.mem_filter.2 ⟨hqL, by unfold View.realK; rw [hq.1, hq.2]; rfl⟩
      · exact List.mem_filter.2 ⟨hyL, by unfold View.realK; rw [hy.1, hy.2]; rfl⟩)
    simpa using this
  omega

/-- PISTON-FREE ROW BOUND [P from the stated assumption]: in a valid machine, if at some tick boundary m of the period
    two different real non-piston blocks exist (e.g. the moved block of a piston-free row and its neighbouring slime,
    `pistonFreeRow_two`, ASSUMED to be machine blocks present at that tick start), then
    |v|₁ (13 C − 24) ≤ 4 (C − 2) T. -/
theorem pistonFreeRow_bound (s m s' : St) (k T : Nat) (v : Vec) (hv : ValidFMI Inv3' s T v)
    (h1 : ReachNZT k s m) (h2 : ReachNZT (T - k) m s') (hobs : Obs.Eq s'.obs (s.obs.shift v))
    (L : List Pos) (hL : L.Nodup) (hcs : ∀ p, s.world p ≠ .air → p ∈ L) (hc : Cov L s s')
    (q y : Pos) (hqy : q ≠ y) (hqL : q ∈ L) (hyL : y ∈ L)
    (hq : m.view.real q = true ∧ pistonT (m.view.blk q).btype = false)
    (hy : m.view.real y = true ∧ pistonT (m.view.blk y).btype = false) :
    v.norm1 * (13 * cntK allT L s.view - 12 * 2) ≤ 4 * (cntK allT L s.view - 2) * T :=
  twoNonPiston_bound s T v hv L hL hcs (two_lift s m s' k T v hv.1 h1 h2 hobs L hc q y hqy hqL hyL hq hy)

/-- LIFT, any number [P]: k different real non-piston cells at a tick boundary of the period give m ≥ k at the start. -/
theorem many_lift (s m s' : St) (k T : Nat) (v : Vec) (hw : WFI Inv3' s) (h1 : ReachNZT k s m)
    (h2 : ReachNZT (T - k) m s') (hobs : Obs.Eq s'.obs (s.obs.shift v)) (L : List Pos) (hc : Cov L s s')
    (D : List Pos) (hD : D.Nodup) (hDL : ∀ x ∈ D, x ∈ L)
    (hnp : ∀ x ∈ D, m.view.real x = true ∧ pistonT (m.view.blk x).btype = false) :
    cntK pistonT L s.view + D.length ≤ cntK allT L s.view := by
  have eA := counts_const s m s' k T v hw h1 h2 hobs L hc allT rfl rfl
  have eP := counts_const s m s' k T v hw h1 h2 hobs L hc pistonT rfl rfl
  rw [← eA, ← eP]
  unfold cntK
  rw [filter_split_len L (m.view.realK pistonT) (m.view.realK allT)
    (fun x hx => by simp [View.realK, allT] at hx ⊢; exact hx.1)]
  have := UM.Facts6.nodup_len_le D (L.filter fun x => m.view.realK allT x && !m.view.realK pistonT x) hD
    (fun x hx => List.mem_filter.2 ⟨hDL x hx, by
      have h := hnp x hx; unfold View.realK; rw [h.1, h.2]; rfl⟩)
  omega

/-- FRONT + PISTON-FREE ROW (slime machines) [P from the stated assumption]: the front block f of the frontmost
    pusher (`front_push_first`), the moved block q of a piston-free row and its neighbouring slime y
    (`pistonFreeRow_two`) are non-pistons with f ≠ q and y ≠ q; y = f is possible (the front block can be that
    slime). With all three different (ASSUMED machine blocks present at a tick boundary m):
    |v|₁ (13 C − 36) ≤ 4 (C − 3) T; otherwise `pistonFreeRow_bound` (m ≥ 2). -/
theorem frontRow_bound (s m s' : St) (k T : Nat) (v : Vec) (hv : ValidFMI Inv3' s T v)
    (h1 : ReachNZT k s m) (h2 : ReachNZT (T - k) m s') (hobs : Obs.Eq s'.obs (s.obs.shift v))
    (L : List Pos) (hL : L.Nodup) (hcs : ∀ p, s.world p ≠ .air → p ∈ L) (hc : Cov L s s')
    (f q y : Pos) (hfq : f ≠ q) (hyq : y ≠ q) (hyf : y ≠ f) (hfL : f ∈ L) (hqL : q ∈ L) (hyL : y ∈ L)
    (hf : m.view.real f = true ∧ pistonT (m.view.blk f).btype = false)
    (hq : m.view.real q = true ∧ pistonT (m.view.blk q).btype = false)
    (hy : m.view.real y = true ∧ pistonT (m.view.blk y).btype = false) :
    v.norm1 * (13 * cntK allT L s.view - 12 * 3) ≤ 4 * (cntK allT L s.view - 3) * T := by
  have hm := many_lift s m s' k T v hv.1 h1 h2 hobs L hc [f, q, y]
    (by simp [hfq, Ne.symm hyf, Ne.symm hyq])
    (fun x hx => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
    (fun x hx => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
  exact densityBound_m s T v hv L hL hcs 3 (by simpa using hm)

/-- f ≠ q [P]: the front block is on the pusher's line (a row with a piston), q's row has no piston. -/
theorem front_ne_rowblock (p q : Pos) (d : Dir) (hrow : ∀ k : Int, q.rel d k ≠ p) : p.rel d ≠ q := by
  intro h; apply hrow (-1); rw [← h, rel_add]; simp [Pos.rel]

end UM.Speed
#print axioms UM.Speed.frontRow_bound
#print axioms UM.Speed.front_ne_rowblock
#print axioms UM.Speed.pistonFreeRow_bound
#print axioms UM.Speed.pistonFreeRow_two
#print axioms UM.Speed.twoNonPiston_bound
