/-
  UM.GeomPull : +x-only traces where acts may also be PULLS by -x-facing sticky pistons
  (research/minusx/REPORT.md).  All block moves are +x, cutters are redstone blocks, sticky blocks are
  not redstone.

  `GeomTraceP` = GeomTrace fields, plus per act a `pull` flag and a `start` block, with
   * (F2')       the cutter is a redstone block; offset in N0, or the back face +ex of a puller (pulls only);
   * (pullStart) for a pull at tick t (= the retraction/move tick): start at pusher-2ex, start in `pushed`,
                 cell pusher-ex holds no block, and pushed.length >= 2 -> start is sticky.
  MODEL NOTE (as in the sketch): `time` of a pull is its move tick and F2 still asks time <= cutT <= retr, so a
  pull's power loss is at its retraction tick (no QC/BUD delay before a pull).

  PROVED (no new axioms):
   (a) `toG`: dropping the back-face attributions gives a GeomTrace, so the row lemmas apply (`pass_red`):
       acts + 9 * (redstone pushes) <= bnd + nBack + 3 nR N + 3 nR rowK C.
   (b) `back_le_pulls`: nBack <= nPulls.
   (c) `pull_gap`: two pulls with the same start are >= 6 ticks apart (row order + F1 + busy; stickiness not used),
       so `a2s_bound`: 6 * (sticky-start pulls) <= nS (N + 5).
   (d) `pull_bound`: 59 |v| <= 18 T, certificate 18,6,6,6,5,18,1 (x5) with Fo/Fs from `myren_bound`.
  EXTRA HYPOTHESIS of (d): pistons AND redstone blocks are periodic as classes (`PeriodicPUpTo`, `PeriodicRUpTo`),
  as for the density bound.  Needed: with only total periodicity the totals-LP relaxation reaches 4/13
  (redstone blocks and pistons slower than sticky blocks), so the uniform-m certificate does not transfer.
-/
import UM.GeomFinal

namespace UM.Myren

structure GeomTraceP extends PistonTrace where
  stepX : ∀ (b : Fin C) (t : Nat), pos b (t + 1) = pos b t ∨ pos b (t + 1) = (pos b t).add ex
  pushMove : ∀ a ∈ acts, ∀ b : Fin C, a.pushed.contains b = true → pos b (a.time + 1) = (pos b a.time).add ex
  inj : ∀ (t : Nat) (b b' : Fin C), pos b t = pos b' t → b = b'
  retr : Act C → Nat
  retr_ge : ∀ a ∈ acts, a.time ≤ retr a
  F1 : ∀ a ∈ acts, ∀ s, a.time ≤ s → s ≤ retr a + 2 → pos a.pusher (s + 1) = pos a.pusher s
  disj : acts.Pairwise (fun a a' => a.pusher = a'.pusher → retr a < a'.time ∨ retr a' < a.time)
  att : Act C → Bool
  bnd : Nat
  attBnd : (acts.filter (fun a => !att a)).length ≤ bnd
  cutter : Act C → Fin C
  offs : Act C → V3
  cutT : Act C → Nat
  pull : Act C → Bool
  start : Act C → Fin C
  isRed : Fin C → Bool
  isSticky : Fin C → Bool
  redNP : ∀ b, isRed b = true → isPiston b = false
  stickyNP : ∀ b, isSticky b = true → isPiston b = false
  stickyNR : ∀ b, isSticky b = true → isRed b = false
  F2 : ∀ a ∈ acts, att a = true →
    isRed (cutter a) = true ∧ (offs a ∈ N0 ∨ (pull a = true ∧ offs a = ex)) ∧ a.time ≤ cutT a ∧ cutT a ≤ retr a ∧
    pos (cutter a) (cutT a) = (pos a.pusher (cutT a)).add (offs a) ∧
    pos (cutter a) (cutT a + 1) = (pos (cutter a) (cutT a)).add ex
  pullStart : ∀ a ∈ acts, pull a = true →
    pos (start a) a.time = (pos a.pusher a.time).add ⟨-2, 0, 0⟩ ∧ a.pushed.contains (start a) = true ∧
    (∀ b, pos b a.time ≠ (pos a.pusher a.time).add ⟨-1, 0, 0⟩) ∧
    (2 ≤ a.pushed.length → isSticky (start a) = true)

/-! ### generic list lemmas -/

theorem gp_and {α : Type} (l : List α) (p q : α → Bool) :
    (l.filter p).length = (l.filter (fun a => p a && q a)).length + (l.filter (fun a => p a && !q a)).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases hp : p a = true <;> by_cases hq : q a = true <;> simp [hp, hq] <;> omega

theorem gp_mono {α : Type} (l : List α) (p q : α → Bool) (h : ∀ a ∈ l, p a = true → q a = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih (fun x hx => h x (by simp [hx]))
    have ha := h a (by simp)
    by_cases hp : p a = true
    · simp [hp, ha hp]; omega
    · by_cases hq : q a = true <;> simp [hp, hq] <;> omega

theorem gp_w {α : Type} (l : List α) (p : α → Bool) :
    (l.map (fun a => if p a = true then 1 else 12)).sum
      = (l.filter p).length + 12 * (l.filter (fun a => !p a)).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases hp : p a = true <;> simp [hp, ih] <;> omega

theorem gp_three {α : Type} (l : List α) (p q r : α → Bool) (h1 : ∀ a, q a = true → p a = false)
    (h2 : ∀ a, r a = true → p a = false) (h3 : ∀ a, r a = true → q a = false) :
    (l.filter p).length + (l.filter q).length + (l.filter r).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases hp : p a = true
    · have hq : q a = false := by cases e : q a; rfl; simp [h1 a e] at hp
      have hr : r a = false := by cases e : r a; rfl; simp [h2 a e] at hp
      simp [hp, hq, hr]; omega
    · by_cases hq : q a = true
      · have hr : r a = false := by cases e : r a; rfl; simp [h3 a e] at hq
        simp [hp, hq, hr]; omega
      · by_cases hr : r a = true <;> simp [hp, hq, hr] <;> omega

theorem v3_iff (a b : V3) : a = b ↔ a.x = b.x ∧ a.y = b.y ∧ a.z = b.z := by
  cases a; cases b; simp

namespace GeomTraceP

variable (T : GeomTraceP)

/-! ### (a) reduction to GeomTrace on the non-back attributions -/

/-- T without the back-face attributions: a GeomTrace (bnd := |acts|, irrelevant for the row lemmas). -/
def toG : GeomTrace where
  toPistonTrace := T.toPistonTrace
  stepX := T.stepX
  pushMove := T.pushMove
  inj := T.inj
  retr := T.retr
  retr_ge := T.retr_ge
  F1 := T.F1
  disj := T.disj
  att a := T.att a && !decide (T.offs a = ex)
  bnd := T.acts.length
  attBnd := List.length_filter_le _ _
  cutter := T.cutter
  offs := T.offs
  cutT := T.cutT
  F2 a ha h := by
    have h' : T.att a = true ∧ ¬ T.offs a = ex := by simpa using h
    obtain ⟨hr, ho, h1, h2, h3, h4⟩ := T.F2 a ha h'.1
    exact ⟨T.redNP _ hr, ho.resolve_right (fun e => h'.2 e.2), h1, h2, h3, h4⟩

abbrev RL : List (Fin T.C) := (List.finRange T.C).filter T.isRed
abbrev SL : List (Fin T.C) := (List.finRange T.C).filter T.isSticky
def nR : Nat := T.RL.length
def nS : Nat := T.SL.length
/-- attributed back-face acts before N -/
def oN (N : Nat) : Nat := ((Apref T.toPushTrace N).filter (fun a => T.att a && decide (T.offs a = ex))).length
/-- pushes of X before N -/
abbrev psh (X : Fin T.C) (N : Nat) : Nat := ((Apref T.toPushTrace N).filter (fun a => a.pushed.contains X)).length

/-- pass inequality over the 9 non-back offsets, cutters = redstone blocks. -/
theorem pass_red (N : Nat) :
    (Apref T.toPushTrace N).length + 9 * (T.RL.map (fun X => T.psh X N)).sum
      ≤ T.bnd + T.oN N + T.nR * (3 * N + 3 * rowK T.C) := by
  have hsplit := len_split T.att (Apref T.toPushTrace N)
  have hun : ((Apref T.toPushTrace N).filter (fun a => !T.att a)).length ≤ T.bnd := by
    have hsub : ((Apref T.toPushTrace N).filter (fun a => !T.att a)).Sublist (T.acts.filter (fun a => !T.att a)) :=
      List.filter_sublist.filter _
    exact Nat.le_trans hsub.length_le T.attBnd
  have hs2 := gp_and (Apref T.toPushTrace N) T.att (fun a => decide (T.offs a = ex))
  have hnd : T.RL.Nodup := List.Pairwise.filter _ (List.nodup_finRange _)
  have hf := fibre T.cutter T.RL hnd
    ((Apref T.toPushTrace N).filter (fun a => T.att a && !decide (T.offs a = ex))) (by
    intro a ha
    have h1 := List.mem_filter.1 ha
    have h2 := List.mem_filter.1 h1.1
    have h3 : T.att a = true := by
      have := h1.2
      simp only [Bool.and_eq_true] at this
      exact this.1
    exact List.mem_filter.2 ⟨List.mem_finRange _, (T.F2 a h2.1 h3).1⟩)
  have hpc : ∀ X ∈ T.RL,
      (((Apref T.toPushTrace N).filter (fun a => T.att a && !decide (T.offs a = ex))).filter
        (fun a => decide (T.cutter a = X))).length + 9 * T.psh X N ≤ 3 * N + 3 * rowK T.C :=
    fun X hX => per_cutter T.toG rowBoundSingle rowBoundTriple X (T.redNP X (List.mem_filter.1 hX).2) N
  have hsum := sum_map_le_const T.RL _ _ hpc
  rw [sum_map_add', sum_map_mul'] at hsum
  have e4 : T.nR = T.RL.length := rfl
  unfold oN
  rw [e4]
  omega

/-! ### (b) nBack <= nPulls -/

theorem ex_notin : ex ∉ N0 := by decide

theorem back_le_pulls (N : Nat) : T.oN N ≤ ((Apref T.toPushTrace N).filter T.pull).length := by
  apply gp_mono
  intro a ha h
  have h' : T.att a = true ∧ T.offs a = ex := by simpa using h
  rcases (T.F2 a (List.mem_filter.1 ha).1 h'.1).2.1 with h1 | h1
  · rw [h'.2] at h1; exact absurd h1 ex_notin
  · exact h1.1

/-! ### (c) gap lemma -/

theorem yz (b : Fin T.C) (t : Nat) : (T.pos b t).y = (T.pos b 0).y ∧ (T.pos b t).z = (T.pos b 0).z := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    rcases T.stepX b t with h | h <;> rw [h] <;> first | exact ih | simp [V3.add, ex, ih]

theorem xmono (b : Fin T.C) (t d : Nat) : (T.pos b t).x ≤ (T.pos b (t + d)).x := by
  induction d with
  | zero => exact Int.le_refl _
  | succ d ih =>
    rw [← Nat.add_assoc]
    rcases T.stepX b (t + d) with h | h <;> rw [h] <;> first | exact ih | (simp [V3.add, ex]; omega)

/-- row order invariance -/
theorem order (u w : Fin T.C) (t0 : Nat) (hy : (T.pos u 0).y = (T.pos w 0).y) (hz : (T.pos u 0).z = (T.pos w 0).z)
    (h : (T.pos u t0).x < (T.pos w t0).x) : ∀ d, (T.pos u (t0 + d)).x < (T.pos w (t0 + d)).x := by
  intro d
  induction d with
  | zero => exact h
  | succ d ih =>
    rw [← Nat.add_assoc]
    rcases T.stepX u (t0 + d) with hu | hu <;> rcases T.stepX w (t0 + d) with hw | hw
    · rw [hu, hw]; exact ih
    · rw [hu, hw]; simp [V3.add, ex]; omega
    · by_cases hl : (T.pos u (t0 + d)).x + 1 < (T.pos w (t0 + d)).x
      · rw [hu, hw]; simp [V3.add, ex]; omega
      · exfalso
        have hyu := T.yz u (t0 + d); have hyw := T.yz w (t0 + d)
        have he : T.pos u (t0 + d + 1) = T.pos w (t0 + d + 1) := by
          rw [hu, hw, v3_iff]; simp [V3.add, ex]; omega
        have := T.inj _ _ _ he
        subst this; omega
    · rw [hu, hw]; simp [V3.add, ex]; omega

theorem moves_somewhere (p b : Fin T.C) (t0 : Nat) : ∀ d,
    (T.pos p t0).x - (T.pos b t0).x < (T.pos p (t0 + d)).x - (T.pos b (t0 + d)).x →
    ∃ s, t0 ≤ s ∧ s < t0 + d ∧ T.pos p (s + 1) ≠ T.pos p s := by
  intro d
  induction d with
  | zero => intro h; rw [Nat.add_zero] at h; omega
  | succ d ih =>
    intro h
    by_cases hm : T.pos p (t0 + d + 1) = T.pos p (t0 + d)
    · have hb := T.xmono b (t0 + d) 1
      rw [← Nat.add_assoc] at h
      rw [hm] at h
      obtain ⟨s, h1, h2, h3⟩ := ih (by omega)
      exact ⟨s, h1, by omega, h3⟩
    · exact ⟨t0 + d, by omega, by omega, hm⟩

theorem act_of_move (p : Fin T.C) (s : Nat) (h : T.pos p (s + 1) ≠ T.pos p s) :
    ∃ a ∈ T.acts, a.time = s ∧ a.pushed.contains p = true := by
  have hm := T.move p s
  have hpos : 0 < ((T.pos p (s + 1)).sub (T.pos p s)).norm1 := by
    rcases T.stepX p s with e | e
    · exact absurd e h
    · rw [e]; simp [V3.add, V3.sub, V3.norm1, ex]; omega
  have : 0 < (T.acts.filter (fun a => a.time == s && a.pushed.contains p)).length := by omega
  obtain ⟨a, ha⟩ := List.exists_mem_of_length_pos this
  have := List.mem_filter.1 ha
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact ⟨a, this.1, this.2.1, this.2.2⟩

theorem busy_two (a a' : Act T.C) (ha : a ∈ T.acts) (ha' : a' ∈ T.acts) (hne : a.time ≠ a'.time) (b : Fin T.C)
    (h1 : a.involves b = true) (h2 : a'.involves b = true) : a.time + 3 ≤ a'.time ∨ a'.time + 3 ≤ a.time := by
  have hp := busy_pairwise T.toPushTrace
  have := RowSingle.pw_forall (R := fun a a' => ∀ b, a.involves b = true → a'.involves b = true →
      a.time + 3 ≤ a'.time ∨ a'.time + 3 ≤ a.time)
    (fun x y h c h1 h2 => (h c h2 h1).symm) _ hp a ha a' ha' (fun e => hne (e ▸ rfl))
  exact this b h1 h2

/-- (c) two pulls with the same start block are >= 6 ticks apart. -/
theorem pull_gap (a1 a2 : Act T.C) (h1 : a1 ∈ T.acts) (h2 : a2 ∈ T.acts) (p1 : T.pull a1 = true)
    (p2 : T.pull a2 = true) (hs : T.start a1 = T.start a2) (hlt : a1.time < a2.time) :
    a1.time + 6 ≤ a2.time := by
  obtain ⟨s1, c1, _, _⟩ := T.pullStart a1 h1 p1
  obtain ⟨s2, _, e2, _⟩ := T.pullStart a2 h2 p2
  rw [hs] at s1 c1
  generalize T.start a2 = b at s1 c1 s2
  generalize ht1 : a1.time = t1 at *
  generalize ht2 : a2.time = t2 at *
  generalize hp : a1.pusher = p at *
  generalize hq : a2.pusher = q at *
  have hmb := T.pushMove a1 h1 b c1
  rw [ht1] at hmb
  have hfp := T.F1 a1 h1 t1 (by omega) (by have := T.retr_ge a1 h1; omega)
  rw [hp] at hfp
  -- coordinates
  rw [v3_iff] at s1 s2 hmb hfp
  simp only [V3.add, ex] at s1 s2 hmb hfp
  have yb1 := T.yz b (t1 + 1); have yp1 := T.yz p (t1 + 1)
  have yq1 := T.yz q (t1 + 1); have yb2 := T.yz b t2; have yq2 := T.yz q t2; have yp2 := T.yz p t2
  have yb0 := T.yz b t1; have yp0 := T.yz p t1
  have hyp : (T.pos p 0).y = (T.pos b 0).y := by omega
  have hzp : (T.pos p 0).z = (T.pos b 0).z := by omega
  have hyq : (T.pos q 0).y = (T.pos b 0).y := by omega
  have hzq : (T.pos q 0).z = (T.pos b 0).z := by omega
  obtain ⟨d, hd⟩ : ∃ d, t2 = t1 + 1 + d := ⟨t2 - (t1 + 1), by omega⟩
  -- q = p
  have hqp : q = p := by
    have xbp : (T.pos p (t1 + 1)).x = (T.pos b (t1 + 1)).x + 1 := by omega
    rcases Int.lt_trichotomy (T.pos q (t1 + 1)).x (T.pos b (t1 + 1)).x with hl | hl | hl
    · have := T.order q b (t1 + 1) hyq hzq hl d
      rw [← hd] at this; omega
    · have he : T.pos q (t1 + 1) = T.pos b (t1 + 1) := by rw [v3_iff]; omega
      have := T.inj _ _ _ he
      subst this; omega
    · rcases Int.lt_trichotomy (T.pos q (t1 + 1)).x (T.pos p (t1 + 1)).x with hl2 | hl2 | hl2
      · omega
      · exact T.inj (t1 + 1) _ _ (by rw [v3_iff]; omega)
      · exfalso
        have o1 := T.order p q (t1 + 1) (by omega) (by omega) hl2 d
        have o2 := T.order b p (t1 + 1) hyp.symm hzp.symm (by omega) d
        rw [← hd] at o1 o2
        apply e2 p
        rw [v3_iff]; simp only [V3.add]; omega
  subst hqp
  obtain ⟨s, hs1, hs2, hs3⟩ := T.moves_somewhere q b (t1 + 1) d (by rw [← hd]; omega)
  obtain ⟨a', ha', hta', hca'⟩ := T.act_of_move q s hs3
  have i1 : a1.involves q = true := by simp [Act.involves, hp]
  have i2 : a2.involves q = true := by simp [Act.involves, hq]
  have i' : a'.involves q = true := by unfold Act.involves; rw [hca', Bool.or_true]
  have b1 := T.busy_two a1 a' h1 ha' (by omega) q i1 i'
  have b2 := T.busy_two a2 a' h2 ha' (by omega) q i2 i'
  omega

/-- pulls with start b before N: at most one per 6 ticks. -/
theorem pull_count (b : Fin T.C) (N : Nat) (l : List (Act T.C)) (hl : l.Sublist T.acts)
    (h : ∀ a ∈ l, T.pull a = true ∧ T.start a = b ∧ a.time < N) : 6 * l.length ≤ N + 5 := by
  have hbp := (busy_pairwise T.toPushTrace).sublist hl
  have hp : l.Pairwise (fun a a' => a.time / 6 ≠ a'.time / 6) := by
    refine List.Pairwise.imp_of_mem ?_ hbp
    intro a a' ha ha' hR
    obtain ⟨pa, sa, _⟩ := h a ha
    obtain ⟨pa', sa', _⟩ := h a' ha'
    have ma := hl.subset ha
    have ma' := hl.subset ha'
    have ia : a.involves b = true := by
      have := (T.pullStart a ma pa).2.1; rw [sa] at this; unfold Act.involves; rw [this, Bool.or_true]
    have ia' : a'.involves b = true := by
      have := (T.pullStart a' ma' pa').2.1; rw [sa'] at this; unfold Act.involves; rw [this, Bool.or_true]
    rcases hR b ia ia' with h1 | h1
    · have := T.pull_gap a a' ma ma' pa pa' (sa.trans sa'.symm) (by omega); omega
    · have := T.pull_gap a' a ma' ma pa' pa (sa'.trans sa.symm) (by omega); omega
  have hn : (l.map (fun a => a.time / 6)).Nodup := List.pairwise_map.2 hp
  have := nodup_len ((N + 5) / 6) _ hn (by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    have := (h a ha).2.2
    omega)
  rw [List.length_map] at this
  omega

/-- sticky-start pulls: 6 * a2s <= nS * (N + 5). -/
theorem a2s_bound (N : Nat) :
    6 * ((Apref T.toPushTrace N).filter (fun a => T.pull a && T.isSticky (T.start a))).length
      ≤ T.nS * (N + 5) := by
  have hnd : T.SL.Nodup := List.Pairwise.filter _ (List.nodup_finRange _)
  have hf := fibre T.start T.SL hnd ((Apref T.toPushTrace N).filter (fun a => T.pull a && T.isSticky (T.start a)))
    (by
      intro a ha
      have := (List.mem_filter.1 ha).2
      simp only [Bool.and_eq_true] at this
      simp [SL, this.2])
  have hb := sum_map_le_const T.SL
    (fun e => 6 * (((Apref T.toPushTrace N).filter (fun a => T.pull a && T.isSticky (T.start a))).filter
      (fun a => decide (T.start a = e))).length) (N + 5) (by
    intro e _
    apply T.pull_count e N
    · exact List.filter_sublist.trans (List.filter_sublist.trans List.filter_sublist)
    · intro a ha
      have m1 := List.mem_filter.1 ha
      have m2 := List.mem_filter.1 m1.1
      have m3 := List.mem_filter.1 m2.1
      simp only [Bool.and_eq_true] at m2
      exact ⟨m2.2.1, by simpa using m1.2, by simpa using m3.2⟩)
  rw [sum_map_mul'] at hb
  rw [show T.nS = T.SL.length from rfl]
  omega

/-! ### displacement and push/pull limit -/

def rtotal (t : Nat) : V3 := vsum (T.RL.map (fun b => T.pos b t))

def PeriodicRUpTo (K Tp : Nat) (v : V3) : Prop :=
  ∀ k : Nat, k ≤ K → T.rtotal (k * Tp) = (T.rtotal 0).add (V3.smul (T.nR * k) v)

theorem red_disp (N : Nat) : ((T.rtotal N).sub (T.rtotal 0)).norm1 ≤ (T.RL.map (fun X => T.psh X N)).sum :=
  Nat.le_trans (vsum_norm _ _ T.RL) (sum_map_le' _ _ _ (fun b _ => move_total T.toPushTrace b N))

theorem stot (N : Nat) :
    ((Apref T.toPushTrace N).map (fun a => a.pushed.length)).sum
      ≤ ((Apref T.toPushTrace N).filter (fun a => T.pull a && !T.isSticky (T.start a))).length
        + 12 * ((Apref T.toPushTrace N).filter (fun a => !(T.pull a && !T.isSticky (T.start a)))).length := by
  rw [← gp_w]
  apply sum_map_le'
  intro a ha
  have ma := (List.mem_filter.1 ha).1
  by_cases hq : (T.pull a && !T.isSticky (T.start a)) = true
  · simp only [hq, ↓reduceIte]
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
    have h4 := (T.pullStart a ma hq.1).2.2.2
    by_cases hl : 2 ≤ a.pushed.length
    · rw [h4 hl] at hq; exact absurd hq.2 (by simp)
    · omega
  · simp only [hq, Bool.false_eq_true, ↓reduceIte]
    exact (T.limit a ma).1

theorem classes : T.nP + T.nR + T.nS ≤ T.C := by
  have := gp_three (List.finRange T.C) T.isPiston T.isRed T.isSticky
    (fun a h => T.redNP a h) (fun a h => T.stickyNP a h) (fun a h => T.stickyNR a h)
  simpa [PistonTrace.nP, nR, nS] using this

end GeomTraceP

/-! ### (d) linear combination -/

theorem pull_cert (c n r s β K1 N m A Sp St B a2n a2s o SR : Nat)
    (hT : 3 * (A + Sp) ≤ n * (N + 2)) (hSp : n * m ≤ Sp)
    (hSt : c * m ≤ St) (hP : St ≤ a2n + 12 * B) (hA : a2n + B = A)
    (hpass : A + 9 * SR ≤ β + o + r * (3 * N + 3 * K1)) (hSR : r * m ≤ SR)
    (ho : o ≤ a2s + a2n) (hS : 6 * a2s ≤ s * (N + 5)) (hM : 13 * m ≤ 4 * N) (hcls : n + r + s ≤ c) :
    59 * (c * m) ≤ 18 * (c * N) + (36 * n + 6 * β + 18 * (r * K1) + 5 * s) := by
  obtain ⟨w, rfl⟩ : ∃ w, c = n + r + s + w := ⟨c - (n + r + s), by omega⟩
  have e1 : (n + r + s + w) * m = n * m + r * m + s * m + w * m := by simp only [Nat.add_mul]
  have e2 : (n + r + s + w) * N = n * N + r * N + s * N + w * N := by simp only [Nat.add_mul]
  have e3 : n * (N + 2) = n * N + 2 * n := by rw [Nat.mul_add]; omega
  have e4 : r * (3 * N + 3 * K1) = 3 * (r * N) + 3 * (r * K1) := by
    rw [Nat.mul_add, Nat.mul_left_comm r 3 N, Nat.mul_left_comm r 3 K1]
  have e5 : s * (N + 5) = s * N + 5 * s := by rw [Nat.mul_add]; omega
  have fo : w * (3 * m) ≤ w * N := Nat.mul_le_mul_left w (by omega)
  have fs : s * (54 * m) ≤ s * (17 * N) := Nat.mul_le_mul_left s (by omega)
  rw [Nat.mul_left_comm] at fo fs
  rw [Nat.mul_left_comm s 17 N] at fs
  omega

theorem pull_limit (a b K0 : Nat) (h : ∀ k : Nat, 59 * (k * a) ≤ 18 * (k * b) + K0) : 59 * a ≤ 18 * b := by
  by_cases hY : 59 * a ≤ 18 * b
  · exact hY
  · exfalso
    have h1 := h (K0 + 1)
    have : 18 * b + 1 ≤ 59 * a := by omega
    have h2 : (K0 + 1) * (18 * b + 1) ≤ (K0 + 1) * (59 * a) := Nat.mul_le_mul_left _ this
    have e1 : (K0 + 1) * (59 * a) = 59 * ((K0 + 1) * a) := by ac_rfl
    have e2 : (K0 + 1) * (18 * b) = 18 * ((K0 + 1) * b) := by ac_rfl
    rw [Nat.mul_add, Nat.mul_one] at h2
    omega

namespace GeomTraceP
variable (T : GeomTraceP)

theorem trace_ineq (N m : Nat) (hM : 13 * m ≤ 4 * N)
    (h1 : T.C * m ≤ ((T.toPushTrace.total N).sub (T.toPushTrace.total 0)).norm1)
    (h2 : T.nP * m ≤ ((T.toPistonTrace.ptotal N).sub (T.toPistonTrace.ptotal 0)).norm1)
    (h3 : T.nR * m ≤ ((T.rtotal N).sub (T.rtotal 0)).norm1) :
    59 * (T.C * m) ≤ 18 * (T.C * N) + (36 * T.nP + 6 * T.bnd + 18 * (T.nR * rowK T.C) + 5 * T.nS) := by
  have hd : 3 * ((Apref T.toPushTrace N).length + ((Apref T.toPushTrace N).map (SpA T.toPistonTrace)).sum)
      ≤ T.nP * (N + 2) := dens_A T.toPistonTrace N
  have hdd : ((T.toPistonTrace.ptotal N).sub (T.toPistonTrace.ptotal 0)).norm1
      ≤ ((Apref T.toPushTrace N).map (SpA T.toPistonTrace)).sum := dens_disp T.toPistonTrace N
  have hall : ((T.toPushTrace.total N).sub (T.toPushTrace.total 0)).norm1
      ≤ ((Apref T.toPushTrace N).map (fun a => a.pushed.length)).sum := dens_all T.toPistonTrace N
  have hP := T.stot N
  have hA := len_split (fun a => T.pull a && !T.isSticky (T.start a)) (Apref T.toPushTrace N)
  have hpass := T.pass_red N
  have hrd := T.red_disp N
  have ho := T.back_le_pulls N
  have hpl := gp_and (Apref T.toPushTrace N) T.pull (fun a => T.isSticky (T.start a))
  have hS := T.a2s_bound N
  have hcls := T.classes
  exact pull_cert T.C T.nP T.nR T.nS T.bnd (rowK T.C) N m _ _ _ _ _ _ _ _
    hd (Nat.le_trans h2 hdd) (Nat.le_trans h1 hall) hP hA hpass (Nat.le_trans h3 hrd) (by omega) hS hM hcls

end GeomTraceP

/-- (d) The +x speed bound 18/59 blocks/tick (6.1017 b/s) with -x sticky pullers. -/
theorem pull_bound (F : Nat → GeomTraceP) (T : Nat) (v : V3) (c β : Nat) (hc : 0 < c)
    (hF : ∀ K, (F K).C = c ∧ (F K).bnd = β ∧ (F K).toPushTrace.PeriodicUpTo K T v ∧
      (F K).toPistonTrace.PeriodicPUpTo K T v ∧ (F K).PeriodicRUpTo K T v) :
    59 * v.norm1 ≤ 18 * T := by
  have hM := myren_bound (fun K => (F K).toPushTrace) T v (fun K => ⟨by
    show 0 < (F K).C
    rw [(hF K).1]; exact hc, (hF K).2.2.1⟩)
  have hk : ∀ k : Nat, 59 * (k * (c * v.norm1)) ≤ 18 * (k * (c * T)) + (36 * c + 6 * β + 18 * (c * rowK c) + 5 * c) := by
    intro k
    obtain ⟨hC, hb, hper, hperP, hperR⟩ := hF k
    have hM' : 13 * (k * v.norm1) ≤ 4 * (k * T) := by
      have := Nat.mul_le_mul_left k hM
      rw [Nat.mul_left_comm k 13, Nat.mul_left_comm k 4] at this; exact this
    have n1 : (((F k).toPushTrace.total (k * T)).sub ((F k).toPushTrace.total 0)).norm1
        = (F k).C * (k * v.norm1) := by
      rw [hper k (Nat.le_refl _), norm_smul_part]
      have : ((((F k).C : Int) * (k : Int)).natAbs) = (F k).C * k := by omega
      rw [this, Nat.mul_assoc]
    have n2 : (((F k).toPistonTrace.ptotal (k * T)).sub ((F k).toPistonTrace.ptotal 0)).norm1
        = (F k).nP * (k * v.norm1) := by
      rw [hperP k (Nat.le_refl _), norm_smul_part]
      have : ((((F k).nP : Int) * (k : Int)).natAbs) = (F k).nP * k := by omega
      rw [this, Nat.mul_assoc]
    have n3 : (((F k).rtotal (k * T)).sub ((F k).rtotal 0)).norm1 = (F k).nR * (k * v.norm1) := by
      rw [hperR k (Nat.le_refl _), norm_smul_part]
      have : ((((F k).nR : Int) * (k : Int)).natAbs) = (F k).nR * k := by omega
      rw [this, Nat.mul_assoc]
    have h := (F k).trace_ineq (k * T) (k * v.norm1) hM' (Nat.le_of_eq n1.symm) (Nat.le_of_eq n2.symm)
      (Nat.le_of_eq n3.symm)
    have hcl := (F k).classes
    rw [hC, hb] at h
    rw [hC] at hcl
    have hr : (F k).nR * rowK c ≤ c * rowK c := Nat.mul_le_mul_right _ (by omega)
    have a1 : k * (c * v.norm1) = c * (k * v.norm1) := by ac_rfl
    have a2 : k * (c * T) = c * (k * T) := by ac_rfl
    rw [a1, a2]
    omega
  have := pull_limit (c * v.norm1) (c * T) _ hk
  have a3 : 59 * (c * v.norm1) = c * (59 * v.norm1) := by ac_rfl
  have a4 : 18 * (c * T) = c * (18 * T) := by ac_rfl
  rw [a3, a4] at this
  exact Nat.le_of_mul_le_mul_left this hc

end UM.Myren
