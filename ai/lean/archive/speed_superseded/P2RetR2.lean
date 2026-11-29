import UM.Speed.P2RetSB
import UM.Speed.P2Shadow

namespace UM.Speed.Ret
open UM UM.Speed

theorem hasBE_false_nm {b : BS} (h : b.hasBE = false) : b.isMoving = false := by
  cases b <;> simp_all [BS.hasBE, BS.isMoving]

theorem gs_wr {t t2 : St} {p : Pos} {st : BS} (hgs : GS t) (hbn : t.beAt p = none)
    (hQ : X.Qx (wr t p st) t2) : GS t2 ∧ ∀ q, q ≠ p → CR (t.world q) (t2.world q) ∧ t.beAt q = t2.beAt q := by
  have hb : ∀ q, t2.beAt q = t.beAt q := fun q => hQ.1.2.1 q
  have hcr : ∀ q, q ≠ p → CR (t.world q) (t2.world q) := by
    intro q hq
    have := hQ.1.2.2 q
    simpa [wr, updFun, hq] using this
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun q hq => ⟨hcr q hq, (hb q).symm⟩⟩
  · intro q be hq; rw [hb q] at hq; exact hgs.gp q be hq
  · intro q hq
    rw [hb q] at hq
    have h1 := hgs.gm q hq
    by_cases hqp : q = p
    · subst hqp; rw [hbn] at hq; exact absurd rfl hq
    · rw [← CR_isMoving (hcr q hqp)]; exact h1
  · have hr := qx_rm hQ
    exact hr.sz (hgs.sz) |> fun h => (by
      intro q id hq
      have := h q id hq
      exact this)
  · have hr := qx_rm hQ
    exact hr.mo hgs.mo


theorem r2_spec (n : Nat) (sticky : Bool) (dir : Dir) (p : Pos) (b1 : Nat) (t1 : St) (hgs : GS t1)
    (hb : (t1.world p).hasBE = false) :
    let mp := BS.moving sticky dir
    let mv := BS.piston sticky (Dir.from3d (b1 &&& 7)) false
    let t2 := ((setBlock n .pistonToMoving p mp 276 512).run t1).2
    let t3 := ((newBE p mp mv dir false true >>= fun id => setBlockEntity id).run t2).2
    t2.oos.isSome = true ∨ (GS t3 ∧ t3.world = t2.world ∧ t3.world p = mp ∧
      (∀ q, q ≠ p → CR (t1.world q) (t3.world q) ∧ t1.beAt q = t3.beAt q) ∧
      t3.beAt p = some (newB p sticky dir mv dir false true)) := by
  intro mp mv t2 t3
  have hnm : (t1.world p).isMoving = false := hasBE_false_nm hb
  have hbn : t1.beAt p = none := by
    cases h : t1.beAt p with
    | none => rfl
    | some _ => exact absurd (hgs.gm p (by simp [h])) (by simp [hnm])
  rcases X.setBlock_specX n .pistonToMoving p mp 276 512 t1 hb (fun _ => hbn) with h | h
  · left; exact h
  right
  obtain ⟨hgs2, hcr2⟩ := gs_wr hgs hbn h
  have hw2 : t2.world p = mp := by
    have := h.1.2.2 p
    have h1 : (wr t1 p mp).world p = mp := by simp [wr, updFun]
    rw [h1] at this
    exact (X.CR_from_moving this rfl)
  have hwr : wr t2 p mp = t2 := by
    unfold wr
    have : updFun t2.world p mp = t2.world := by
      funext q; by_cases hq : q = p
      · subst hq; simp [updFun, hw2]
      · simp [updFun, hq]
    rw [this]
  have hok : BeOK t2 := ⟨fun q id hq => hgs2.sz q id hq, fun q id hq hr => by
    have := hgs2.gp q _ (beAt_of_live t2 q id hq hr); exact this⟩
  have e : ((addBE p mp mv dir false true).run t2).2 = t3 := by
    show ((newBE p mp mv dir false true >>= fun id => setBlockEntity id).run (wr t2 p mp)).2 = _
    rw [hwr]
  obtain ⟨hw3, hok3, hbp, hbo⟩ := addBE_view p sticky dir mv dir false true t2 hok t3 e
  obtain ⟨sw, sm, ssz, snew, sold⟩ := addBE_spec p sticky dir mv dir false true t2 hok
  rw [e] at sw sm ssz snew sold
  have hw3' : t3.world = t2.world := by
    rw [hw3]; funext q; by_cases hq : q = p
    · subst hq; simp [updFun, hw2]; rfl
    · simp [updFun, hq]
  have hw3p : t3.world p = mp := by rw [hw3', hw2]
  refine ⟨⟨?_, ?_, hok3.1, ?_⟩, hw3', hw3p, fun q hq => ⟨?_, ?_⟩, hbp⟩
  · intro q be hq
    by_cases hqp : q = p
    · subst hqp; rw [hbp] at hq; cases hq; rfl
    · rw [hbo q hqp] at hq; exact hgs2.gp q be hq
  · intro q hq
    by_cases hqp : q = p
    · subst hqp; rw [hw3p]; rfl
    · rw [hbo q hqp] at hq; rw [hw3']; exact hgs2.gm q hq
  · intro i hi
    rw [ssz] at hi
    by_cases hlt : i < t2.bes.size
    · rw [sold i hlt]
      have := hgs2.mo i hlt
      split <;> simpa using this
    · have : i = t2.bes.size := by omega
      subst this
      rw [snew]
      simp [newB, nbe', mv, BS.isMoving]
  · rw [hw3']; exact hcr2 q hq |>.1
  · rw [hbo q hq]; exact (hcr2 q hq).2

end UM.Speed.Ret
