/-
  UM.Speed.SlimeFreeB : the rear sum under a shift, and the final bound `slimeFreeFrom`.
-/
import UM.Speed.SlimeFreeT

namespace UM.Speed
open UM

/-- cover-independent description of the rear cells. -/
def rearP (V : View) (d : Dir) (p : Pos) : Prop :=
  V.real p = true ∧ ∀ q, V.real q = true → sameRow d p q → ¬ dotD d q < dotD d p

theorem rearIn_iff {L : List Pos} {V : View} (d : Dir) (hc : ∀ q, V.real q = true → q ∈ L) (p : Pos) :
    rearIn L V d p = true ↔ rearP V d p := by
  unfold rearIn rearP
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq,
    decide_eq_false_iff_not]
  constructor
  · rintro ⟨hr, H⟩
    refine ⟨hr, fun q hq hs hlt => ?_⟩
    have := H q (hc q hq)
    rcases this with (h | h) | h
    · rw [hq] at h; cases h
    · exact h hs
    · exact h hlt
  · rintro ⟨hr, H⟩
    refine ⟨hr, fun q hq => ?_⟩
    by_cases h1 : V.real q = true
    · by_cases h2 : sameRow d p q
      · exact Or.inr (H q h1 h2)
      · exact Or.inl (Or.inr h2)
    · exact Or.inl (Or.inl (by simpa using h1))

theorem rear_perm {L1 L2 : List Pos} {V : View} (d : Dir) (n1 : L1.Nodup) (n2 : L2.Nodup)
    (c1 : ∀ q, V.real q = true → q ∈ L1) (c2 : ∀ q, V.real q = true → q ∈ L2) :
    (L1.filter (rearIn L1 V d)).Perm (L2.filter (rearIn L2 V d)) := by
  refine (List.perm_ext_iff_of_nodup (List.Nodup.sublist List.filter_sublist n1)
    (List.Nodup.sublist List.filter_sublist n2)).2 (fun a => ?_)
  simp only [List.mem_filter, rearIn_iff d c1, rearIn_iff d c2]
  constructor
  · rintro ⟨_, h⟩; exact ⟨c2 a h.1, h⟩
  · rintro ⟨_, h⟩; exact ⟨c1 a h.1, h⟩

theorem rearCnt_indep {L1 L2 : List Pos} {V : View} (d : Dir) (n1 : L1.Nodup) (n2 : L2.Nodup)
    (c1 : ∀ q, V.real q = true → q ∈ L1) (c2 : ∀ q, V.real q = true → q ∈ L2) :
    rearCnt L1 V d = rearCnt L2 V d := (rear_perm d n1 n2 c1 c2).length_eq

theorem cnt_indep {L1 L2 : List Pos} {V : View} (n1 : L1.Nodup) (n2 : L2.Nodup)
    (c1 : ∀ q, V.real q = true → q ∈ L1) (c2 : ∀ q, V.real q = true → q ∈ L2) :
    cnt L1 V = cnt L2 V := by
  have := (indepK allT V ⟨0, 0, 0⟩ n1 n2
    (fun p hp => c1 p (realK_split hp).1) (fun p hp => c2 p (realK_split hp).1)).1
  rwa [cntK_all, cntK_all] at this

/-! ## translation -/

theorem sameRow_unshift (d : Dir) (k : Nat) (v : Vec)
    (hv : v = ⟨k * d.step.1, k * d.step.2.1, k * d.step.2.2⟩) (p q : Pos) :
    sameRow d (p.unshift v) (q.unshift v) ↔ sameRow d p q := by
  subst hv
  cases p; cases q
  cases d <;> simp [sameRow, dotD, Pos.rel, Dir.step, Pos.unshift] <;> omega

theorem dotD_unshift (d : Dir) (k : Nat) (v : Vec)
    (hv : v = ⟨k * d.step.1, k * d.step.2.1, k * d.step.2.2⟩) (p : Pos) :
    dotD d p = dotD d (p.unshift v) + k := by
  subst hv
  cases p
  cases d <;> simp [dotD, Dir.step, Pos.unshift] <;> omega

theorem rearP_shift {v : Vec} {V' V : View} (h : ShV v V' V) (d : Dir) (k : Nat)
    (hv : v = ⟨k * d.step.1, k * d.step.2.1, k * d.step.2.2⟩) (p : Pos) :
    rearP V' d p ↔ rearP V d (p.unshift v) := by
  unfold rearP
  rw [real_shift h p]
  refine and_congr Iff.rfl ⟨fun H q' hq' hs hlt => ?_, fun H q hq hs hlt => ?_⟩
  · have hq : V'.real (q'.shift v) = true := by rw [real_shift h, unshift_shift]; exact hq'
    have hs' : sameRow d p (q'.shift v) := by
      rw [← sameRow_unshift d k v hv, unshift_shift]; exact hs
    have e2 := dotD_unshift d k v hv (q'.shift v)
    have e3 := dotD_unshift d k v hv p
    rw [unshift_shift] at e2
    exact H _ hq hs' (by omega)
  · have hq' : V.real (q.unshift v) = true := by rw [← real_shift h]; exact hq
    have hs' : sameRow d (p.unshift v) (q.unshift v) := (sameRow_unshift d k v hv p q).2 hs
    have e2 := dotD_unshift d k v hv q
    have e3 := dotD_unshift d k v hv p
    exact H _ hq' hs' (by omega)

theorem sum_dotD (d : Dir) (k : Nat) (v : Vec)
    (hv : v = ⟨k * d.step.1, k * d.step.2.1, k * d.step.2.2⟩) : ∀ l : List Pos,
    (l.map (dotD d)).sum = ((l.map (Pos.unshift v)).map (dotD d)).sum + (l.length : Int) * k
  | [] => by simp
  | x :: xs => by
    have := sum_dotD d k v hv xs
    have h2 := dotD_unshift d k v hv x
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add, Int.add_mul] at this ⊢
    omega

theorem rear_shift {v : Vec} {V' V : View} (h : ShV v V' V) (d : Dir) (k : Nat)
    (hv : v = ⟨k * d.step.1, k * d.step.2.1, k * d.step.2.2⟩) {L : List Pos} (hn : L.Nodup)
    (c : ∀ p, V.real p = true → p ∈ L) (c' : ∀ p, V'.real p = true → p ∈ L) :
    rearCnt L V' d = rearCnt L V d ∧ rearSum L V' d = rearSum L V d + (rearCnt L V d : Int) * k := by
  have hn' : (L.map (Pos.unshift v)).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    refine List.Pairwise.imp (fun {a b} hab hh => hab (unshift_inj v hh)) hn
  have c2 : ∀ q, V.real q = true → q ∈ L.map (Pos.unshift v) := by
    intro q hq
    refine List.mem_map.2 ⟨q.shift v, c' _ ?_, unshift_shift v q⟩
    rw [real_shift h, unshift_shift]; exact hq
  have hpred : ∀ p, rearIn L V' d p = rearIn (L.map (Pos.unshift v)) V d (p.unshift v) := by
    intro p
    rw [Bool.eq_iff_iff, rearIn_iff d c', rearIn_iff d c2, rearP_shift h d k hv]
  have hmap : (L.filter (rearIn L V' d)).map (Pos.unshift v) =
      (L.map (Pos.unshift v)).filter (rearIn (L.map (Pos.unshift v)) V d) := by
    have : (rearIn (L.map (Pos.unshift v)) V d ∘ Pos.unshift v) = rearIn L V' d :=
      funext fun p => (hpred p).symm
    rw [List.filter_map, this]
  have hp := rear_perm (V := V) d hn' hn c2 c
  have hlen : rearCnt L V' d = rearCnt L V d := by
    unfold rearCnt
    rw [← List.length_map (f := Pos.unshift v), hmap]
    exact hp.length_eq
  refine ⟨hlen, ?_⟩
  unfold rearSum
  rw [sum_dotD d k v hv, hmap, perm_sum_int (hp.map _)]
  have : (L.filter (rearIn L V' d)).length = rearCnt L V d := hlen
  rw [this]

theorem norm1_axis (d : Dir) (k : Nat) :
    (⟨k * d.step.1, k * d.step.2.1, k * d.step.2.2⟩ : Vec).norm1 = k := by
  cases d <;> simp [Myren.V3.norm1, Dir.step] <;> omega

theorem slimeFreeFrom : SlimeFreeFrom := by
  intro hP2R s T v d ⟨hw, hT, _, _, hsf, hbe, ⟨k, hk⟩, s', hr, hobs⟩ L hL hLc
  obtain ⟨M, hM, A, R, f⟩ := chainR hP2R d T hw hsf hbe hr
  obtain ⟨L0, hc⟩ := cover_exists f L hLc
  have cr : ∀ p, s.view.real p = true → p ∈ L := fun p hp => hLc p (real_nonair _ _ hp)
  have cr0 : ∀ p, s.view.real p = true → p ∈ L0 := fun p hp => hc.2.1 p (real_nonair _ _ hp)
  have cr0' : ∀ p, s'.view.real p = true → p ∈ L0 := fun p hp => cov_succ f hc p (real_nonair _ _ hp)
  have hsh := shv_of_obs hobs
  have hn1 : v.norm1 = k := by rw [hk]; exact norm1_axis d k
  have hcnt : cnt L0 s'.view = cnt L0 s.view := by
    have := (shift_statsK allT hsh ⟨0, 0, 0⟩ hc.1 (fun p hp => cr0 p (realK_split hp).1)
      (fun p hp => cr0' p (realK_split hp).1)).1
    rwa [cntK_all, cntK_all] at this
  have hR := R.2 L0 hc hcnt
  obtain ⟨hrc, hrs⟩ := rear_shift hsh d k hk hc.1 cr0 cr0'
  obtain ⟨b1, b2⟩ := bound_k allT A f hc hobs
  have hS := sumK_ones M hM
  have hQ : rearCnt L0 s.view d * k ≤ ones M := by
    have : ((rearCnt L0 s.view d * k : Nat) : Int) ≤ (ones M : Int) := by
      push_cast; omega
    exact_mod_cast this
  have i1 : cnt L s.view = cnt L0 s.view := cnt_indep hL hc.1 cr cr0
  have i2 : rearCnt L s.view d = rearCnt L0 s.view d := rearCnt_indep d hL hc.1 cr cr0
  rw [cntK_all] at b1 b2
  rw [hn1] at b1 ⊢
  rw [i1, i2]
  generalize cnt L0 s.view = C at *
  generalize rearCnt L0 s.view d = r at *
  generalize sumK allT M = S at *
  generalize ones M = Q at *
  generalize M.length = P at *
  have e1 : k * (13 * C + 11 * r) = 13 * (C * k) + 11 * (r * k) := by
    rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm k C, Nat.mul_left_comm k 11 r, Nat.mul_comm k r]
  have e2 : 4 * C * T = 4 * (T * C) := by rw [Nat.mul_assoc, Nat.mul_comm C T]
  rw [e1, e2]
  omega

end UM.Speed
#print axioms UM.Speed.slimeFreeFrom
