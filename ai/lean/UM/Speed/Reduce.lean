import UM.Speed.Spec

/-! ## (from Reduce) -/
/-
  UM.Speed.Reduce : glue.  `reduce` : the five lemma interfaces (+ handling-preservation of the block-tick and
  block-entity phases, `HandSpec`) imply `SpeedBound`.
-/

namespace UM.Speed
open UM

/-! ## Handling flag: neither phase 1 nor phase 3 changes it (the engine never writes it) -/
def HandSpec : Prop := (∀ n s, (ph1 n s).handling = s.handling) ∧ (∀ n s, (ph3 n s).handling = s.handling)

/-! ## Frames and logs -/

theorem frame_refl (s : St) : Frame s s := ⟨⟨[], rfl⟩, fun p h => absurd rfl h, id⟩

theorem touched_left {a m b : St} {p : Pos} (h : Ext m b) (t : Touched a m p) : Touched a b p := by
  obtain ⟨n1, e1, o, n, site, hm⟩ := t
  obtain ⟨n2, e2⟩ := h
  exact ⟨n2 ++ n1, by rw [e2, e1, List.append_assoc], o, n, site, List.mem_append_right _ hm⟩

theorem touched_right {a m b : St} {p : Pos} (h : Ext a m) (t : Touched m b p) : Touched a b p := by
  obtain ⟨n2, e2, o, n, site, hm⟩ := t
  obtain ⟨n1, e1⟩ := h
  exact ⟨n2 ++ n1, by rw [e2, e1, List.append_assoc], o, n, site, List.mem_append_left _ hm⟩

theorem ext_trans {a m b : St} (h1 : Ext a m) (h2 : Ext m b) : Ext a b := by
  obtain ⟨n1, e1⟩ := h1
  obtain ⟨n2, e2⟩ := h2
  exact ⟨n2 ++ n1, by rw [e2, e1, List.append_assoc]⟩

theorem frame_trans {a m b : St} (h1 : Frame a m) (h2 : Frame m b) : Frame a b := by
  obtain ⟨e1, w1, o1⟩ := h1
  obtain ⟨e2, w2, o2⟩ := h2
  refine ⟨ext_trans e1 e2, fun p hp => ?_, fun h => o2 (o1 h)⟩
  by_cases h : m.world p = a.world p
  · exact touched_right e1 (w2 p (by rw [h]; exact hp))
  · exact touched_left e2 (w1 p h)

theorem zt_mono {a b : St} (h : Ext a b) : zeroTicks a ≤ zeroTicks b := by
  obtain ⟨n, e⟩ := h
  unfold zeroTicks
  rw [e, List.filter_append, List.length_append]
  omega

theorem oos_back {a b : St} (h : Frame a b) (hb : b.oos = none) : a.oos = none := by
  cases ha : a.oos with
  | none => rfl
  | some x =>
    have h1 : a.oos.isSome = true := by rw [ha]; rfl
    have := h.2.2 h1
    rw [hb] at this
    simp at this

/-! ## Accounting -/

theorem Acct.cast {S P K S' P' K' : Nat} {a b : St} (hS : S = S') (hP : P = P') (hK : K = K')
    (h : Acct S P K a b) : Acct S' P' K' a b := by subst hS hP hK; exact h

theorem cov_left {L : List Pos} {a m b : St} (hE : Ext m b) (c : Cov L a b) : Cov L a m :=
  ⟨c.1, c.2.1, fun p t => c.2.2 p (touched_left hE t)⟩

theorem cov_right {L : List Pos} {a m b : St} (hF : Frame a m) (hE : Ext m b) (c : Cov L a b) :
    Cov L m b := by
  refine ⟨c.1, fun p hp => ?_, fun p t => c.2.2 p (touched_right hF.1 t)⟩
  by_cases h : m.world p = a.world p
  · exact c.2.1 p (by rw [← h]; exact hp)
  · exact c.2.2 p (touched_left hE (hF.2.1 p h))

theorem Acct.comp {S1 P1 K1 S2 P2 K2 : Nat} {a m b : St} (h1 : Acct S1 P1 K1 a m)
    (h2 : Acct S2 P2 K2 m b) (f1 : Frame a m) (e2 : Ext m b) :
    Acct (S1 + S2) (P1 + P2) (K1 + K2) a b := by
  intro u L hu c
  obtain ⟨hc1, hq1⟩ := h1 u L hu (cov_left e2 c)
  obtain ⟨hc2, hq2⟩ := h2 u L hu (cov_right f1 e2 c)
  refine ⟨by omega, fun heq => ?_⟩
  have e1 : cnt L m.view = cnt L a.view := by omega
  have e3 : cnt L b.view = cnt L m.view := by omega
  obtain ⟨p1, q1⟩ := hq1 e1
  obtain ⟨p2, q2⟩ := hq2 e3
  rw [e1] at q2
  refine ⟨by omega, ?_⟩
  rw [Nat.add_mul]
  omega

theorem acct_view {a b : St} (h : a.view = b.view) : Acct 0 0 0 a b := by
  intro u L hu c
  rw [← h]
  refine ⟨Nat.le_refl _, fun _ => ⟨Int.le_add_of_nonneg_right (by decide), by simp⟩⟩

/-! ## One tick -/

theorem inv_pre {s : St} (h : Inv s) : Inv (pre s) :=
  ⟨h.upIdle, h.notTicking, h.noPending, h.mapSize, h.mapLive, h.liveMapped, h.tickOnce, h.movedOK⟩

theorem inv_mid {s : St} (h : Inv s) : Inv (mid s) :=
  ⟨h.upIdle, h.notTicking, h.noPending, h.mapSize, h.mapLive, h.liveMapped, h.tickOnce, h.movedOK⟩

theorem frame_pre (s : St) : Frame s (pre s) :=
  ⟨⟨[], rfl⟩, fun p h => absurd rfl h, id⟩

theorem frame_mid (s : St) : Frame s (mid s) :=
  ⟨⟨[], rfl⟩, fun p h => absurd rfl h, id⟩

theorem tick_core (hF : FrameSpec) (hI : InvSpec) (hH : HandSpec) (h1 : P1Spec) (h2 : P2Spec)
    (h3 : P3Spec) {n : Nat} {s a0 a1 a2 a3 a4 : St} (ha0 : a0 = pre s) (ha1 : a1 = ph1 n a0)
    (ha2 : a2 = ph2 n a1) (ha3 : a3 = mid a2) (ha4 : a4 = ph3 n a3) (hinv : Inv s)
    (hso : s.oos = none) (hso' : a4.oos = none) (hnz : zeroTicks a4 = zeroTicks s) :
    ∃ S P, S ≤ 12 * P ∧ Acct S P 1 s a4 ∧ Inv a4 ∧ a4.handling = false ∧ Frame s a4 := by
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
  have hi0 : Inv a0 := by rw [ha0]; exact inv_pre hinv
  have hl1 : a1.handling = true := by
    have := hH.1 n a0; rw [← ha1] at this; rw [this]; exact hl0
  have hi1 : Inv a1 := by
    rw [ha1]; exact hI.1 n a0 hi0 hl0 (by rw [← ha1]; exact o2)
  have hi2 : Inv a2 := by
    rw [ha2]; exact hI.2.1 n a1 hi1 hl1 (by rw [← ha2]; exact o3)
  have hi3 : Inv a3 := by rw [ha3]; exact inv_mid hi2
  have hi4 : Inv a4 := by
    rw [ha4]; exact hI.2.2 n a3 hi3 hl3 (by rw [← ha4]; exact hso')
  have hl4 : a4.handling = false := by
    have := hH.2 n a3; rw [← ha4] at this; rw [this]; exact hl3
  have nz1 : NZ a0 a1 := by unfold NZ at *; omega
  have nz2 : NZ a1 a2 := by unfold NZ at *; omega
  have nz3 : NZ a3 a4 := by unfold NZ at *; omega
  have A0 : Acct 0 0 0 s a0 := acct_view (by rw [ha0]; rfl)
  have A1 : Acct 0 0 0 a0 a1 := by
    have := h1 n a0 hi0 hl0 (by rw [ha0]; exact hso) (by rw [← ha1]; exact o2) (by rw [← ha1]; exact nz1)
    rw [← ha1] at this; exact this
  obtain ⟨S, P, hSP, A2⟩ := h2 n a1 hi1 hl1 o2 (by rw [← ha2]; exact o3) (by rw [← ha2]; exact nz2)
  have A3 : Acct 0 0 0 a2 a3 := acct_view (by rw [ha3]; rfl)
  have A4 : Acct 0 0 1 a3 a4 := by
    have := h3 n a3 hi3 hl3 o4 (by rw [← ha4]; exact hso') (by rw [← ha4]; exact nz3)
    rw [← ha4] at this; exact this
  have A2' : Acct S P 0 a1 a2 := by rw [ha2]; exact A2
  have B1 := A0.comp A1 f0 f1.1
  have B2 := B1.comp A2' (frame_trans f0 f1) f2.1
  have B3 := B2.comp A3 (frame_trans (frame_trans f0 f1) f2) f3.1
  have B4 := B3.comp A4 (frame_trans (frame_trans (frame_trans f0 f1) f2) f3) f4.1
  refine ⟨S, P, hSP, B4.cast (by omega) (by omega) (by omega), hi4, hl4, ?_⟩
  exact frame_trans (frame_trans (frame_trans (frame_trans f0 f1) f2) f3) f4

theorem tick_step (hF : FrameSpec) (hI : InvSpec) (hH : HandSpec) (h1 : P1Spec) (h2 : P2Spec)
    (h3 : P3Spec) {s s' : St} (hw : WF s) (hs : StepNZT s s') :
    ∃ S P, S ≤ 12 * P ∧ Acct S P 1 s s' ∧ WF s' ∧ Frame s s' := by
  obtain ⟨⟨hso, n, hrun, hso'⟩, hnz⟩ := hs
  have hrun : s' = ph3 n (mid (ph2 n (ph1 n (pre s)))) := hrun.symm
  obtain ⟨S, P, hSP, A, hi, hl, f⟩ := tick_core hF hI hH h1 h2 h3 (n := n) (s := s) (a0 := pre s)
    (a1 := ph1 n (pre s)) (a2 := ph2 n (ph1 n (pre s))) (a3 := mid (ph2 n (ph1 n (pre s))))
    (a4 := s') rfl rfl rfl rfl hrun hw.1 hso hso' hnz
  exact ⟨S, P, hSP, A, ⟨hi, hl⟩, f⟩

theorem chain (hF : FrameSpec) (hI : InvSpec) (hH : HandSpec) (h1 : P1Spec) (h2 : P2Spec)
    (h3 : P3Spec) : ∀ (T : Nat) {s s' : St}, WF s → ReachNZT T s s' →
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
    obtain ⟨S1, P1, hS1, A1, hwm, f1⟩ := tick_step hF hI hH h1 h2 h3 hw hs
    obtain ⟨S2, P2, hS2, A2, f2⟩ := ih hwm hr
    exact ⟨S1 + S2, P1 + P2, by omega, (A1.comp A2 f1 f2.1).cast rfl rfl (Nat.add_comm _ _),
      frame_trans f1 f2⟩


/-! ## Covers -/

def dd : List Pos → List Pos
  | [] => []
  | x :: xs => x :: (dd xs).filter (fun y => decide (y ≠ x))

theorem mem_dd {p : Pos} : ∀ {l : List Pos}, p ∈ dd l ↔ p ∈ l
  | [] => by simp [dd]
  | x :: xs => by
    simp only [dd, List.mem_cons, List.mem_filter, mem_dd (l := xs), decide_eq_true_eq]
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h
      · by_cases hx : p = x
        · exact Or.inl hx
        · exact Or.inr ⟨h, hx⟩

theorem nodup_dd : ∀ (l : List Pos), (dd l).Nodup
  | [] => List.nodup_nil
  | x :: xs => by
    simp only [dd]
    rw [List.nodup_cons]
    refine ⟨?_, List.Nodup.sublist List.filter_sublist (nodup_dd xs)⟩
    intro h
    simp [List.mem_filter] at h

def writePos : List Change → List Pos
  | [] => []
  | .write p _ _ _ :: cs => p :: writePos cs
  | _ :: cs => writePos cs

theorem mem_writePos {p : Pos} : ∀ {l : List Change}, p ∈ writePos l ↔ ∃ o n site, Change.write p o n site ∈ l
  | [] => by simp [writePos]
  | .write q o n site :: cs => by
    simp only [writePos, List.mem_cons, mem_writePos (l := cs)]
    constructor
    · rintro (h | ⟨o', n', s', h⟩)
      · subst h; exact ⟨o, n, site, Or.inl rfl⟩
      · exact ⟨o', n', s', Or.inr h⟩
    · rintro ⟨o', n', s', h | h⟩
      · cases h; exact Or.inl rfl
      · exact Or.inr ⟨o', n', s', h⟩
  | .schedule _ _ :: cs => by
    simp only [writePos, mem_writePos (l := cs), List.mem_cons]
    constructor
    · rintro ⟨o, n, s, h⟩; exact ⟨o, n, s, Or.inr h⟩
    · rintro ⟨o, n, s, h | h⟩
      · cases h
      · exact ⟨o, n, s, h⟩
  | .event _ _ :: cs => by
    simp only [writePos, mem_writePos (l := cs), List.mem_cons]
    constructor
    · rintro ⟨o, n, s, h⟩; exact ⟨o, n, s, Or.inr h⟩
    · rintro ⟨o, n, s, h | h⟩
      · cases h
      · exact ⟨o, n, s, h⟩
  | .newBE _ :: cs => by
    simp only [writePos, mem_writePos (l := cs), List.mem_cons]
    constructor
    · rintro ⟨o, n, s, h⟩; exact ⟨o, n, s, Or.inr h⟩
    · rintro ⟨o, n, s, h | h⟩
      · cases h
      · exact ⟨o, n, s, h⟩

theorem cover_exists {s s' : St} (hf : Frame s s') (Ls : List Pos)
    (hs : ∀ p, s.world p ≠ .air → p ∈ Ls) : ∃ L, Cov L s s' := by
  obtain ⟨new0, e0⟩ := hf.1
  refine ⟨dd (Ls ++ writePos new0), nodup_dd _, fun p hp => ?_, fun p t => ?_⟩
  · rw [mem_dd]; exact List.mem_append_left _ (hs p hp)
  · obtain ⟨new, e, o, n, site, hm⟩ := t
    have : new = new0 := by
      rw [e0] at e; exact (List.append_cancel_right e).symm
    subst this
    rw [mem_dd]; exact List.mem_append_right _ (mem_writePos.2 ⟨o, n, site, hm⟩)

theorem real_nonair (V : View) (p : Pos) (h : V.real p = true) : V.world p ≠ .air := by
  unfold View.real at h
  intro ha
  rw [ha] at h
  simp [realBS] at h


/-! ## Independence of the cover -/

theorem perm_sum_int {l1 l2 : List Int} (h : l1.Perm l2) : l1.sum = l2.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [List.sum_cons, ih]
  | swap x y l => simp [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem filt_perm (V : View) {L1 L2 : List Pos} (n1 : L1.Nodup) (n2 : L2.Nodup)
    (c1 : ∀ p, V.real p = true → p ∈ L1) (c2 : ∀ p, V.real p = true → p ∈ L2) :
    (L1.filter V.real).Perm (L2.filter V.real) := by
  refine (List.perm_ext_iff_of_nodup (List.Nodup.sublist List.filter_sublist n1)
    (List.Nodup.sublist List.filter_sublist n2)).2 (fun a => ?_)
  simp only [List.mem_filter]
  constructor
  · rintro ⟨_, h⟩; exact ⟨c2 a h, h⟩
  · rintro ⟨_, h⟩; exact ⟨c1 a h, h⟩

theorem indep (V : View) (u : Vec) {L1 L2 : List Pos} (n1 : L1.Nodup) (n2 : L2.Nodup)
    (c1 : ∀ p, V.real p = true → p ∈ L1) (c2 : ∀ p, V.real p = true → p ∈ L2) :
    cnt L1 V = cnt L2 V ∧ phi L1 u V = phi L2 u V ∧ pot L1 V = pot L2 V := by
  have h := filt_perm V n1 n2 c1 c2
  refine ⟨h.length_eq, perm_sum_int (h.map _), (h.map V.w).sum_nat⟩

/-! ## Shifted views -/

def ShV (v : Vec) (V' V : View) : Prop :=
  (∀ p, V'.world p = V.world (p.unshift v)) ∧ (∀ p, V'.be p = V.be (p.unshift v))

theorem rel_unshift (v : Vec) (p : Pos) (f : Dir) (k : Int) :
    (p.rel f k).unshift v = (p.unshift v).rel f k := by
  rcases hs : f.step with ⟨dx, dy, dz⟩
  simp only [Pos.rel, Pos.unshift, hs, Pos.mk.injEq]
  refine ⟨by omega, by omega, by omega⟩

theorem real_shift {v : Vec} {V' V : View} (h : ShV v V' V) (p : Pos) :
    V'.real p = V.real (p.unshift v) := by
  simp only [View.real, h.1 p, h.2 p]

theorem w_shift {v : Vec} {V' V : View} (h : ShV v V' V) (p : Pos) :
    V'.w p = V.w (p.unshift v) := by
  simp only [View.w, h.1 p, h.2 p, h.1, h.2, rel_unshift]

theorem unshift_inj (v : Vec) {p q : Pos} (h : p.unshift v = q.unshift v) : p = q := by
  cases p; cases q
  simp only [Pos.unshift, Pos.mk.injEq] at h ⊢
  refine ⟨by omega, by omega, by omega⟩

theorem unshift_shift (v : Vec) (q : Pos) : (q.shift v).unshift v = q := by
  cases q
  simp only [Pos.unshift, Pos.shift, Pos.mk.injEq]
  refine ⟨by omega, by omega, by omega⟩

def dv (u v : Vec) : Int := u.x * v.x + u.y * v.y + u.z * v.z

theorem dot_unshift (u v : Vec) (p : Pos) : dot u p = dot u (p.unshift v) + dv u v := by
  simp only [dot, dv, Pos.unshift, Int.mul_sub]
  omega

theorem sum_dot (u v : Vec) : ∀ l : List Pos,
    (l.map (dot u)).sum = ((l.map (Pos.unshift v)).map (dot u)).sum + (l.length : Int) * dv u v
  | [] => by simp
  | x :: xs => by
    have := sum_dot u v xs
    have h2 := dot_unshift u v x
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add, Int.add_mul] at this ⊢
    omega

theorem shift_stats {v : Vec} {V' V : View} (h : ShV v V' V) (u : Vec) {L : List Pos}
    (hn : L.Nodup) (c : ∀ p, V.real p = true → p ∈ L) (c' : ∀ p, V'.real p = true → p ∈ L) :
    cnt L V' = cnt L V ∧ phi L u V' = phi L u V + (cnt L V : Int) * dv u v ∧ pot L V' = pot L V := by
  have hn' : (L.map (Pos.unshift v)).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    refine List.Pairwise.imp (fun {a b} hab hh => hab (unshift_inj v hh)) hn
  have c2 : ∀ q, V.real q = true → q ∈ L.map (Pos.unshift v) := by
    intro q hq
    refine List.mem_map.2 ⟨q.shift v, c' _ ?_, unshift_shift v q⟩
    rw [real_shift h, unshift_shift]; exact hq
  have hmap : (L.filter V'.real).map (Pos.unshift v) = (L.map (Pos.unshift v)).filter V.real := by
    have : (V.real ∘ Pos.unshift v) = V'.real := funext fun p => (real_shift h p).symm
    rw [List.filter_map, this]
  obtain ⟨i1, i2, i3⟩ := indep V u hn hn' c c2
  have hlen : (L.filter V'.real).length = cnt (L.map (Pos.unshift v)) V := by
    unfold cnt; rw [← hmap, List.length_map]
  have hcnt : cnt L V' = cnt L V := by
    unfold cnt at hlen i1 ⊢
    rw [hlen, ← i1]
  refine ⟨hcnt, ?_, ?_⟩
  · unfold phi at *
    rw [sum_dot u v (L.filter V'.real), hmap, i2]
    have : (L.filter V'.real).length = cnt L V := hcnt
    rw [this]
  · unfold pot at *
    rw [i3, ← hmap, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
    exact w_shift h p


/-! ## From the observable equality to shifted views -/

theorem obs_be (s : St) (q : Pos) : (s.obs.beAt q).map ObsBE.v = s.view.be q := by
  simp only [St.obs, St.view, St.beAt]
  cases s.beMap q with
  | none => rfl
  | some id => by_cases h : s.bes[id]!.removed = true <;> simp [h, obsBE, ObsBE.v, BE.v]

theorem shv_of_obs {s s' : St} {v : Vec} (h : Obs.Eq s'.obs (s.obs.shift v)) :
    ShV v s'.view s.view := by
  obtain ⟨hw, _, _, _, _, hb, _, _⟩ := h
  refine ⟨fun p => hw p, fun p => ?_⟩
  rw [← obs_be, ← obs_be, hb p]
  simp only [Obs.shift, Option.map_map]
  congr 1

/-! ## Sign vector -/

def sgn (a : Int) : Int := if 0 < a then 1 else if a < 0 then -1 else 0

theorem sgn_le (a : Int) : (sgn a).natAbs ≤ 1 := by
  by_cases h1 : 0 < a
  · rw [sgn, if_pos h1]; decide
  · by_cases h2 : a < 0
    · rw [sgn, if_neg h1, if_pos h2]; decide
    · rw [sgn, if_neg h1, if_neg h2]; decide

theorem sgn_mul (a : Int) : sgn a * a = (a.natAbs : Int) := by
  by_cases h1 : 0 < a
  · rw [sgn, if_pos h1]; omega
  · by_cases h2 : a < 0
    · rw [sgn, if_neg h1, if_pos h2]; omega
    · rw [sgn, if_neg h1, if_neg h2]; omega

theorem dv_sign (v : Vec) : dv ⟨sgn v.x, sgn v.y, sgn v.z⟩ v = (v.norm1 : Int) := by
  simp only [dv, Myren.V3.norm1, Int.natCast_add, sgn_mul]

/-! ## The theorem -/

theorem cov_succ {L : List Pos} {s s' : St} (hf : Frame s s') (c : Cov L s s') (p : Pos)
    (hp : s'.world p ≠ .air) : p ∈ L := by
  by_cases h : s'.world p = s.world p
  · exact c.2.1 p (by rw [← h]; exact hp)
  · exact c.2.2 p (hf.2.1 p h)

theorem reduce (hF : FrameSpec) (hI : InvSpec) (hH : HandSpec) (h1 : P1Spec) (h2 : P2Spec)
    (h3 : P3Spec) : SpeedBound := by
  intro s T v ⟨hw, hT, ⟨Ls, hLs⟩, ⟨p0, hp0⟩, s', hr, hobs⟩
  obtain ⟨S, P, hSP, A, f⟩ := chain hF hI hH h1 h2 h3 T hw hr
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

/-! ## (from ReduceI) -/
/- UM.Speed.ReduceI : `reduce` for an arbitrary (stronger) invariant I with I → Inv. -/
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
