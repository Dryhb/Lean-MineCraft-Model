import UM.Speed.Final
import UM.Speed.DefsK
namespace UM.Speed
open UM

theorem CR_bt {x y : BS} (h : CR x y) (hr : realBS y = true) : x.btype = y.btype := by
  rcases h with rfl | ⟨e, c⟩ | ⟨r, rfl⟩
  · rfl
  · exact e
  · simp [realBS] at hr

theorem blk_nm (V : View) (p : Pos) (hm : (V.world p).isMoving = false) : V.blk p = V.world p := by
  unfold View.blk
  cases hw : V.world p <;> simp_all [BS.isMoving]

theorem blk_m (s : St) (p : Pos) (hm : (s.world p).isMoving = true) :
    s.view.blk p = match s.beAt p with | some e => e.moved | none => BS.air := by
  unfold View.blk
  cases hw : s.world p <;> simp_all [BS.isMoving, St.view]
  cases s.beAt p <;> simp [BE.v]

theorem realK_of {k : BType → Bool} {V : View} {p : Pos} (h1 : V.real p = true) (h2 : k (V.blk p).btype = true) :
    V.realK k p = true := by simp [View.realK, h1, h2]

theorem realK_split {k : BType → Bool} {V : View} {p : Pos} (h : V.realK k p = true) :
    V.real p = true ∧ k (V.blk p).btype = true := by
  simpa [View.realK] using h

/-- acct_of_pw for a class -/
theorem acctK_of_pw {a b : St} (k : BType → Bool) (K : Nat)
    (hr : ∀ p, b.view.realK k p = true → a.view.realK k p = true)
    (hw : ∀ p, b.view.realK k p = true → a.view.w p ≤ b.view.w p + K) : AcctK k 0 0 K a b := by
  intro u L _ _
  have hsub := filter_sub_of_imp L (b.view.realK k) (a.view.realK k) (fun x _ hx => hr x hx)
  have hle : cntK k L b.view ≤ cntK k L a.view := hsub.length_le
  refine ⟨hle, fun heq => ?_⟩
  have hl : (L.filter (b.view.realK k)) = (L.filter (a.view.realK k)) := hsub.eq_of_length heq
  have hmem : ∀ x ∈ L.filter (b.view.realK k), b.view.realK k x = true := fun x hx => (List.mem_filter.1 hx).2
  refine ⟨?_, ?_⟩
  · have : phiK k L u b.view = phiK k L u a.view := by unfold phiK; rw [hl]
    omega
  · have h1 : potK k L a.view = ((L.filter (b.view.realK k)).map a.view.w).sum := by unfold potK; rw [hl]
    have h2 := sum_map_le (L.filter (b.view.realK k)) a.view.w b.view.w K (fun x hx => hw x (hmem x hx))
    have h3 : cntK k L b.view = (L.filter (b.view.realK k)).length := rfl
    have h4 : cntK k L a.view = cntK k L b.view := heq.symm
    have h5 : potK k L b.view = ((L.filter (b.view.realK k)).map b.view.w).sum := rfl
    rw [h1, h5, h4, h3]; omega

theorem Qs.blk {a b : St} (h : Qs a b) {p : Pos} (hr : b.view.real p = true) :
    (a.view.blk p).btype = (b.view.blk p).btype := by
  have hmv := CR_isMoving (h.2.2 p)
  by_cases hm : (b.world p).isMoving = true
  · have := Qs.moving h hm
    have hma : (a.world p).isMoving = true := by rw [this]; exact hm
    rw [blk_m a p hma, blk_m b p hm, h.2.1 p]
  · have hm' : (b.world p).isMoving = false := by simpa using hm
    have hm2 : (a.world p).isMoving = false := by rw [hmv]; exact hm'
    rw [blk_nm _ _ hm2, blk_nm _ _ hm']
    rw [real_nm _ _ hm'] at hr
    exact CR_bt (h.2.2 p) hr

theorem Qs.acctK {a b : St} (h : Qs a b) (k : BType → Bool) : AcctK k 0 0 0 a b :=
  acctK_of_pw k 0 (fun p hr => by
      obtain ⟨h1, h2⟩ := realK_split hr
      exact realK_of (h.real h1) (by rw [h.blk h1]; exact h2))
    (fun p hr => by rw [h.w (realK_split hr).1]; omega)

theorem p1K : P1K := by
  intro n s _ _ _ _ _ k
  exact (blockTicksPhase_sq n s trivial).acctK k

#print axioms p1K
end UM.Speed
