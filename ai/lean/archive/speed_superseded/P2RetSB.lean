import UM.Speed.P2RetFT

namespace UM.Speed.Ret
open UM UM.Speed

/-- removing the block entity at `c`: only the entry at `c` disappears. -/
theorem rbe_qy (V : St) (c : Pos) (hgp : GP V) (hsz : Sz V) :
    let V' := ((removeBlockEntity c).run V).2
    V'.world = V.world ∧ (∀ q, q ≠ c → V'.beAt q = V.beAt q) ∧ V'.beAt c = none ∧ Rm V V' := by
  intro V'
  cases hm : V.beMap c with
  | none =>
    obtain ⟨r1, r2, r3, r4⟩ := X.removeBE_none c V hm
    have hb : ∀ q, V'.beAt q = V.beAt q := by
      intro q; unfold St.beAt; rw [r2, r3]
    refine ⟨r1, fun q _ => hb q, ?_, ⟨by rw [r2], fun q => Or.inr (by rw [r3]), fun id _ => by rw [r2]⟩⟩
    rw [hb c]; unfold St.beAt; rw [hm]
  | some id =>
    obtain ⟨r1, r2, r3, r4⟩ := X.removeBE_some c V id hm
    have hid : id < V.bes.size := hsz c id hm
    have hnone : V'.beAt c = none := by unfold St.beAt; rw [r3 c]; simp [updFun]
    have hfo : ∀ j, j ≠ id → V'.bes[j]! = V.bes[j]! := by
      intro j hj; rw [r2]; exact X.bes_modify_ne _ _ _ _ hj
    have hfi : V'.bes[id]! = { V.bes[id]! with removed := true } := by
      rw [r2]; exact X.bes_modify_self _ _ _ hid
    refine ⟨r1, fun q hq => ?_, hnone, ⟨by rw [r2]; simp, fun q => ?_, fun j hj => ?_⟩⟩
    · unfold St.beAt
      rw [r3 q]
      simp only [updFun, hq, if_false]
      cases hq' : V.beMap q with
      | none => rfl
      | some j =>
        by_cases hj : j = id
        · subst hj
          by_cases hr : V.bes[j]!.removed = true
          · have e1 : V.beAt q = none := by unfold St.beAt; rw [hq']; simp [hr]
            simp [hr, hfi]
          · have hr' : V.bes[j]!.removed = false := by simpa using hr
            exfalso
            have h1 := hgp q _ (beAt_of_live V q j hq' hr')
            have h2 := hgp c _ (beAt_of_live V c j hm hr')
            rw [h1] at h2; exact hq h2
        · simp only [hfo j hj]
    · rw [r3 q]; by_cases hq : q = c
      · subst hq; exact Or.inl (by simp [updFun])
      · exact Or.inr (by simp [updFun, hq])
    · by_cases hjj : j = id
      · subst hjj; rw [hfi]
      · rw [hfo j hjj]

/-- the world-blind part of `GS`. -/
structure GQ (t : St) : Prop where
  gp : GP t
  sz : Sz t
  mo : MO t

theorem GS.gq {t : St} (h : GS t) : GQ t := ⟨h.gp, h.sz, h.mo⟩

theorem Qy.gq {c : Pos} {a b : St} (h : Qy c a b) (ha : GQ a) : GQ b := by
  refine ⟨?_, h.2.2.2.sz ha.sz, h.2.2.2.mo ha.mo⟩
  intro q be hq
  by_cases hqc : q = c
  · subst hqc
    rcases h.2.2.1 with h' | h'
    · rw [h'] at hq; cases hq
    · rw [h'] at hq; exact ha.gp q be hq
  · rw [h.2.1 q hqc] at hq; exact ha.gp q be hq

/-- `Qy` followed by a strict clearing of the entry at `c`. -/
def Qz (c : Pos) (a b : St) : Prop := Qy c a b ∧ b.beAt c = none

theorem Qy.refl' (c : Pos) (a : St) : Qy c a a := ⟨fun _ => CR_refl _, fun _ _ => rfl, Or.inr rfl, Rm.refl a⟩

/-- Hoare-style judgement: a computation that is `Qz`-below its start (for states with `GQ`). -/
def Sz1 {α} (c : Pos) (P : St → Prop) (m : M α) : Prop := ∀ s, P s → GQ s → Qz c s (m.run s).2

theorem Sz1_bind_Qy {α β} {c : Pos} {P : St → Prop} {m : M α} {f : α → M β} (K : α → St → St → Prop)
    (hm : ∀ s, P s → GQ s → Qy c s (m.run s).2 ∧ K (m.run s).1 s (m.run s).2)
    (hf : ∀ x, Sz1 c (fun s1 => ∃ s, P s ∧ GQ s ∧ Qy c s s1 ∧ K x s s1) (f x)) : Sz1 c P (m >>= f) := by
  intro s hp hg
  obtain ⟨h1, h2⟩ := hm s hp hg
  have := hf (m.run s).1 (m.run s).2 ⟨s, hp, hg, h1, h2⟩ (h1.gq hg)
  exact ⟨h1.trans this.1, this.2⟩

theorem Sz1_rbe {β} {c : Pos} {P : St → Prop} {K : M β} (hK : X.Sq (fun _ => True) K) :
    Sz1 c P (removeBlockEntity c >>= fun _ => K) := by
  intro s hp hg
  obtain ⟨w, hb, hn, hr⟩ := rbe_qy s c hg.gp hg.sz
  have hq1 : Qy c s ((removeBlockEntity c).run s).2 := ⟨fun q => by rw [w]; exact CR_refl _, hb, Or.inl hn, hr⟩
  have hq2 := hK ((removeBlockEntity c).run s).2 trivial
  have hq3 : Qy c ((removeBlockEntity c).run s).2 (K.run ((removeBlockEntity c).run s).2).2 := Qy.of_Qx c hq2
  refine ⟨hq1.trans hq3, ?_⟩
  show (K.run ((removeBlockEntity c).run s).2).2.beAt c = none
  rw [hq2.1.2.1 c]; exact hn

theorem getBE_run_some (c : Pos) (s : St) (id : Nat) (h : ((getBE c).run s).1 = some id) :
    s.beMap c = some id ∧ s.bes[id]!.removed = false ∧ ((getBE c).run s).2 = s := by
  unfold getBE at h ⊢
  rw [X.getA'] at h ⊢
  cases hm : s.beMap c with
  | none => simp [hm] at h
  | some j =>
    simp only [hm] at h ⊢
    by_cases hr : s.bes[j]!.removed = true
    · simp [hr] at h
    · have hr' : s.bes[j]!.removed = false := by simpa using hr
      simp only [hr', Bool.false_eq_true, if_false] at h ⊢
      have h' : some j = some id := h
      have : j = id := Option.some.inj h'
      subst this
      exact ⟨rfl, hr', rfl⟩


theorem ft_nm_qy (m id : Nat) (c : Pos) (s : St) (hgq : GQ s) (hmap : s.beMap c = some id)
    (hlive : s.bes[id]!.removed = false) (hnm : (s.world c).isMoving = false) :
    Qy c s ((beFinalTick m id).run s).2 := by
  cases m with
  | zero =>
    rw [beFinalTick.eq_1]
    exact Qy.of_Qx c (X.Sq_outOfFuel s trivial)
  | succ k =>
    have hid : id < s.bes.size := hgq.sz c id hmap
    have hpos : s.bes[id]!.pos = c := hgq.gp c _ (beAt_of_live s c id hmap hlive)
    rw [ft_eq, ftBody_run]
    by_cases hc : (s.bes[id]!.hasLevel && decide (s.bes[id]!.progressO < 2)) = true
    · rw [if_pos hc, hpos]
      obtain ⟨hq, hSx, hSw⟩ := ftC_qy s id c hgq.gp hmap hlive hid
      rw [ftAfter_nm k _ (ftC s id c) (by rw [hpos, hSw]; exact hnm)]
      exact hq
    · rw [if_neg hc]
      exact Qy.refl' c s


def SqWz {α} (c : Pos) (st : BS) (P : St → Prop) (m : M α) : Prop :=
  ∀ s, P s → ∃ s1, X.Wst c st s s1 ∧ Qz c s1 (m.run s).2

theorem SqWz_getS {α} {c st P} (q : Pos) {f : BS → M α}
    (hf : ∀ x, SqWz c st (fun s => P s ∧ s.world q = x) (f x)) : SqWz c st P (getS q >>= f) :=
  fun s hs => hf _ s ⟨hs, rfl⟩

theorem SqWz_ctx {α} {c st P} {m : M α} (F : Prop) (hF : ∀ s, P s → F) (h : F → SqWz c st P m) : SqWz c st P m :=
  fun s hs => h (hF s hs) s hs

theorem SqWz_ite_neg {α} {c st P} {d : Prop} [Decidable d] {m1 m2 : M α} (hd : ¬ d) (h : SqWz c st P m2) :
    SqWz c st P (if d then m1 else m2) := by
  intro s hs; simp only [hd, ite_false]; exact h s hs

theorem gq_of_wst {c st} {a b : St} (h : X.Wst c st a b) (ha : GQ a) : GQ b := by
  obtain ⟨-, h1, h2, -⟩ := h
  have hb : ∀ q, b.beAt q = a.beAt q := by intro q; unfold St.beAt; rw [h1, h2]
  refine ⟨fun q be hq => ha.gp q be (by rw [← hb q]; exact hq), fun q id hq => ?_, fun id hid => ?_⟩
  · rw [h2] at hq; rw [h1]; exact ha.sz q id hq
  · rw [h1] at hid ⊢; exact ha.mo id hid

theorem SqWz_write {α} {c st P} (hP : ∀ s, P s → GQ s) (site : Site) (old : BS) {f : Unit → M α}
    (hf : Sz1 c (fun s1 => ∃ s, P s ∧ X.Wst c st s s1) (f ())) : SqWz c st P (writeCell site c old st >>= f) := by
  intro s hs
  have w : X.Wst c st s ((writeCell site c old st).run s).2 := ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨_, w, hf _ ⟨s, hs, w⟩ (gq_of_wst w (hP s hs))⟩


theorem chunkSet_mvz (m : Nat) (site : Site) (p : Pos) (fl : Nat) (hfl : bit fl 256 = false) :
    SqWz p BS.air (fun s => GQ s ∧ (s.world p).isMoving = true) (chunkSet (m+1) site p BS.air fl) := by
  have ih := X.SQ.all m
  have hst : BS.air.isMoving = false := rfl
  have hbs := X.hasBE_of_nm hst
  unfold chunkSet
  refine SqWz_getS p fun old => ?_
  refine SqWz_ctx (old.isMoving = true) (fun s hs => hs.2 ▸ hs.1.2) fun hm => ?_
  have hne : ¬ (old == BS.air) = true := by
    intro h
    have : old = BS.air := by simpa using h
    rw [this] at hm; cases hm
  refine SqWz_ite_neg hne ?_
  refine SqWz_write (fun s hs => hs.1.1) _ _ ?_
  dsimp only
  have hc : (old.btype != BS.air.btype && old.hasBE) = true := by
    have o1 : old.btype = .moving := (isMoving_btype old).1 hm
    have o2 : old.hasBE = true := by cases old <;> simp_all [BS.isMoving, BS.hasBE]
    rw [o1, o2]
    decide
  have hG := X.chunkG ih p BS.air old fl
  have hT : X.Sq0 (if (old.btype != BS.air.btype && (bit fl 1 || bit fl 64)) = true then
      (affectRemoval m old p (bit fl 64) >>= fun _ => getS p >>= fun y => if (y.btype != BS.air.btype) = true then pure none else
        if (!bit fl 512) = true then (UM.onPlace m BS.air p old (bit fl 64) >>= fun _ => getS p >>= fun _ => pure (some old))
        else (getS p >>= fun _ => pure (some old)))
      else (getS p >>= fun y => if (y.btype != BS.air.btype) = true then pure none else
        if (!bit fl 512) = true then (UM.onPlace m BS.air p old (bit fl 64) >>= fun _ => getS p >>= fun _ => pure (some old))
        else (getS p >>= fun _ => pure (some old)))) := by
    split
    · exact X.Sq0_bind (ih.affectRemoval _ _ _) fun _ => hG
    · exact hG
  simp only [hc, hbs, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hfl' : (!bit fl 256) = true := by simp [hfl]
  rw [if_pos hfl']
  refine Sz1_bind_Qy (K := fun r s s1 => ∀ id, r = some id → s.beMap p = some id ∧ s.bes[id]!.removed = false ∧ s1 = s) ?_ ?_
  · intro s hp hg
    refine ⟨Qy.of_Qx p (X.Sq_getBE p s trivial), fun id hid => ?_⟩
    obtain ⟨a1, a2, a3⟩ := getBE_run_some p s id hid
    exact ⟨a1, a2, a3⟩
  · intro r
    cases r with
    | none =>
      dsimp only
      exact Sz1_rbe (X.Sq_true hT)
    | some id =>
      dsimp only
      refine Sz1_bind_Qy (K := fun _ _ _ => True) ?_ ?_
      · intro s1 hp hg
        obtain ⟨s, ⟨s0, ⟨⟨-, -⟩, hw⟩, hwst⟩, hgs, hq, hk⟩ := hp
        obtain ⟨k1, k2, k3⟩ := hk id rfl
        have hnm : (s.world p).isMoving = false := by rw [hwst.1]; simp [updFun]; rfl
        subst k3
        exact ⟨ft_nm_qy m id p s1 hg k1 k2 hnm, trivial⟩
      · intro _
        exact Sz1_rbe (X.Sq_true hT)



theorem fin_of2 {c : Pos} {t s1 t' : St} (hW : X.Wst c BS.air t s1) (hz : Qz c s1 t') : Fin c t t' := by
  obtain ⟨w1, b1, m1, -⟩ := hW
  have hb : ∀ q, s1.beAt q = t.beAt q := by intro q; unfold St.beAt; rw [b1, m1]
  refine ⟨fun q hq => ⟨?_, ?_⟩, ?_, hz.2, ?_⟩
  · have := hz.1.1 q
    rw [w1] at this
    simpa [updFun, hq] using this
  · rw [← hb q]; exact (hz.1.2.1 q hq).symm
  · have := hz.1.1 c
    rw [w1] at this
    simp [updFun] at this
    exact CR_air_l this
  · exact Rm.trans ⟨by rw [b1], fun q => Or.inr (by rw [m1]), fun id _ => by rw [b1]⟩ hz.1.2.2.2

theorem sb_air (n : Nat) (site : Site) (c : Pos) (t : St) (hgs : GS t) :
    ((setBlock n site c .air 3 512).run t).2.oos.isSome = true ∨
      Fin c t ((setBlock n site c .air 3 512).run t).2 := by
  cases n with
  | zero =>
    left; rw [setBlock.eq_1]; exact outOfFuel_oos (α := Bool) t
  | succ k1 =>
  cases k1 with
  | zero =>
    left
    rw [setBlock_eq, chunkSet.eq_1]
    show ((setBlockRest 0 c .air 3 512 none).run ((outOfFuel : M (Option BS)).run t).2).2.oos.isSome = true
    exact outOfFuel_oos (α := Option BS) t
  | succ m =>
    by_cases hmv : (t.world c).isMoving = true
    · right
      obtain ⟨s1, hW, hz⟩ := chunkSet_mvz m site c 3 (by decide) t ⟨hgs.gq, hmv⟩
      rw [setBlock_eq]
      have hr := X.setBlockRest_sqX (m+1) (X.SQ.all _) c .air 3 512 ((chunkSet (m+1) site c .air 3).run t).1
        ((chunkSet (m+1) site c .air 3).run t).2 trivial
      refine fin_of2 hW ⟨(hz.1.trans (Qy.of_Qx c hr)), ?_⟩
      show (((setBlockRest (m+1) c .air 3 512 ((chunkSet (m+1) site c .air 3).run t).1).run
        ((chunkSet (m+1) site c .air 3).run t).2).2).beAt c = none
      rw [hr.1.2.1 c]; exact hz.2
    · have hnm : (t.world c).isMoving = false := by simpa using hmv
      have hbn : t.beAt c = none := by
        cases h : t.beAt c with
        | none => rfl
        | some b => exact absurd (hgs.gm c (by rw [h]; simp)) hmv
      rcases X.setBlock_specX (m+2) site c .air 3 512 t (X.hasBE_of_nm hnm) (fun h => by cases h) with h | h
      · left; exact h
      · right
        exact fin_of (S := t) (s1 := wr t c .air) c (Qy.refl' c t) hbn rfl ⟨rfl, rfl, rfl, rfl⟩ h

end UM.Speed.Ret
