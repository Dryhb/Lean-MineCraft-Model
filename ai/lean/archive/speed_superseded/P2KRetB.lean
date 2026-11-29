/-
  UM.Speed.P2KRetB : finalTick of an active block entity, the retraction prefix with NW / class bookkeeping.
-/
import UM.Speed.P2KRetA

namespace UM.Speed.Ret
open UM UM.Speed

theorem ft_specK (k : Nat) (t : St) (id : Nat) (x : Pos) (hgs : GS t) (hmap : t.beMap x = some id)
    (hlive : t.bes[id]!.removed = false) (hact : t.bes[id]!.hasLevel = true ∧ t.bes[id]!.progressO < 2) :
    ((beFinalTick (k+1) id).run t).2.oos.isSome = true ∨
      zeroTicks t < zeroTicks ((beFinalTick (k+1) id).run t).2 ∨
      (Fin x t ((beFinalTick (k+1) id).run t).2 ∧ t.bes[id]!.source = true) := by
  have hid : id < t.bes.size := hgs.sz x id hmap
  have hbeAt := beAt_of_live t x id hmap hlive
  have hpos : t.bes[id]!.pos = x := hgs.gp x _ hbeAt
  have hmv : t.bes[id]!.moved.isMoving = false := hgs.mo id hid
  have hwx : (t.world x).isMoving = true := hgs.gm x (by rw [hbeAt]; simp)
  rw [ft_eq, ftBody_run]
  by_cases hc : ¬ (t.bes[id]!.hasLevel && decide (t.bes[id]!.progressO < 2)) = true
  · exact absurd (by simp [hact.1, hact.2]) hc
  have hc' : (t.bes[id]!.hasLevel && decide (t.bes[id]!.progressO < 2)) = true := by simpa using hc
  rw [if_pos hc', hpos]
  obtain ⟨hq, hSx, hSw⟩ := ftC_qy t id x hgs.gp hmap hlive hid
  generalize hS : ftC t id x = S at hq hSx hSw
  have hSlog : S.log = t.log := by rw [← hS]; exact ftC_log t id x
  have hSm : S.beMap x = none := by
    have := (ftC_facts t id x hmap hid).2.1 x
    rw [hS] at this; rw [this]; simp [updFun]
  obtain ⟨sg, fg, hmvx⟩ : ∃ sg fg, S.world x = BS.moving sg fg := by
    have : (S.world x).isMoving = true := by rw [hSw]; exact hwx
    cases h : S.world x <;> simp_all [BS.isMoving]
  have hbepos : (t.bes[id]!).pos = x := hpos
  rw [ftAfter_mv k _ S sg fg (by rw [hbepos]; exact hmvx)]
  unfold ftMid
  by_cases hsrc : t.bes[id]!.source = true
  · rw [if_pos hsrc]
    unfold ftJp
    rw [hbepos]
    simp only [hsrc, if_true]
    have hP : (S.world x).isMoving = true ∧ S.beMap x = none := ⟨by rw [hmvx]; rfl, hSm⟩
    have hFr := frame_aar k (Upd.simple x BS.air.btype)
      ((setBlock k Site.finalTick x BS.air 3 512).run S).2
    rcases X.setBlock_land k Site.finalTick x BS.air 3 512 rfl S hP with hl | ⟨s1, hW, hQ⟩
    · left
      exact frame_oos hFr hl
    · right; right
      have hQ2 := (X.SQ.all k).addAndRun (Upd.simple x BS.air.btype)
        ((setBlock k Site.finalTick x BS.air 3 512).run S).2 trivial
      exact ⟨fin_of x hq hSx hSw hW (hQ.trans hQ2), by simp [hsrc]⟩
  · rw [if_neg hsrc]
    have hsrc' : t.bes[id]!.source = false := by simpa using hsrc
    unfold ftJp
    rw [hbepos]
    simp only [hsrc', Bool.false_eq_true, if_false]
    obtain ⟨u1, u2, u3, u4, u5⟩ := X.ufns_spec t.bes[id]!.moved x S
    generalize hR : (updateFromNeighbourShapes t.bes[id]!.moved x).run S = R at u1 u2 u3 u4 u5
    obtain ⟨ns, S3⟩ := R
    dsimp only at u1 u2 u3 u4 u5 ⊢
    have hnm : ns.isMoving = false := by rw [← CR_isMoving u1]; exact hmv
    have hne : S3.world x ≠ ns := by
      intro h
      have : (S3.world x).isMoving = true := by rw [u2, hSw]; exact hwx
      rw [h, hnm] at this; cases this
    have hfs : Frame S S3 := by
      have := pres_updateFromNeighbourShapes frameTickOK.toPrimOK t.bes[id]!.moved x S
      rw [hR] at this; exact this
    have z1 := zeroTicks_mono hfs.1
    have hFr := frame_aar k (Upd.simple x ns.btype)
      ((setBlock k Site.finalTickPlace x ns 3 512).run S3).2
    have z3 := zeroTicks_mono hFr.1
    have hres : ((do let ns ← updateFromNeighbourShapes t.bes[id]!.moved x
                     discard (setBlock k Site.finalTickPlace x ns 3 512)
                     addAndRun k (Upd.simple x ns.btype) : M Unit).run S).2 =
        ((addAndRun k (Upd.simple x ns.btype)).run ((setBlock k Site.finalTickPlace x ns 3 512).run S3).2).2 := by
      rw [X.bindA', hR]
      dsimp only
      rw [X.bindA']
      rfl
    rw [hres]
    rcases sb_zero k x ns 3 512 S3 hne with hl | hz
    · left; exact frame_oos hFr hl
    · right; left
      have : zeroTicks S = zeroTicks t := by unfold zeroTicks; rw [hSlog]
      omega


end UM.Speed.Ret
