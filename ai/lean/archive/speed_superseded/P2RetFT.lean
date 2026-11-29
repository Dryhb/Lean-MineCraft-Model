import UM.Speed.P2RetBE

namespace UM.Speed.Ret
open UM UM.Speed

def ftJp (k : Nat) (be : BE) (ns : BS) : M Unit := do
  discard <| setBlock k (if be.source = true then Site.finalTick else Site.finalTickPlace) be.pos ns 3 512
  addAndRun k (Upd.simple be.pos ns.btype)

def ftMid (k : Nat) (be : BE) : M Unit := do
  if be.source = true then ftJp k be BS.air
  else do
    let ns ← updateFromNeighbourShapes be.moved be.pos
    ftJp k be ns

def ftAfter (k : Nat) (be : BE) : M Unit := do
  match ← getS be.pos with
  | .moving .. => ftMid k be
  | _ => pure ()

def ftBodyB (k id : Nat) (be : BE) : M Unit :=
  if be.hasLevel && decide (be.progressO < 2) then do
    beSet id fun b => { b with progress := 2, progressO := 2 }
    removeBlockEntity be.pos
    beSet id fun b => { b with removed := true }
    ftAfter k be
  else pure ()

def ftBody (k id : Nat) : M Unit := do
  let be ← beOf id
  ftBodyB k id be

theorem ft_eq (k id : Nat) : beFinalTick (k+1) id = ftBody k id := by
  rw [beFinalTick.eq_2]
  rfl

/-- the state after the three block-entity operations of `beFinalTick`. -/
def ftC (t : St) (id : Nat) (x : Pos) : St :=
  let S1 : St := { t with bes := t.bes.modify id (fun b => { b with progress := 2, progressO := 2 }) }
  let T := ((removeBlockEntity x).run S1).2
  { T with bes := T.bes.modify id (fun b => { b with removed := true }) }

theorem ftBody_run (k id : Nat) (t : St) :
    (ftBody k id).run t =
      if (t.bes[id]!.hasLevel && decide (t.bes[id]!.progressO < 2)) = true then
        (ftAfter k t.bes[id]!).run (ftC t id t.bes[id]!.pos)
      else ((), t) := by
  show (ftBodyB k id t.bes[id]!).run t = _
  unfold ftBodyB
  by_cases h : (t.bes[id]!.hasLevel && decide (t.bes[id]!.progressO < 2)) = true
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]; rfl


theorem ftC_facts (t : St) (id : Nat) (x : Pos) (hmap : t.beMap x = some id) (hid : id < t.bes.size) :
    (ftC t id x).world = t.world ∧ (∀ q, (ftC t id x).beMap q = updFun t.beMap x none q) ∧
    (ftC t id x).bes.size = t.bes.size ∧ (∀ j, j ≠ id → (ftC t id x).bes[j]! = t.bes[j]!) ∧
    (ftC t id x).bes[id]! = { t.bes[id]! with progress := 2, progressO := 2, removed := true } := by
  obtain ⟨S1, hS1⟩ : ∃ S1 : St, S1 = { t with bes := t.bes.modify id (fun b => { b with progress := 2, progressO := 2 }) } := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : St, T = ((removeBlockEntity x).run S1).2 := ⟨_, rfl⟩
  have hdef : ftC t id x = { T with bes := T.bes.modify id (fun b => { b with removed := true }) } := by
    unfold ftC; rw [hT, hS1]
  have hm1 : S1.beMap x = some id := by rw [hS1]; exact hmap
  obtain ⟨r1, r2, r3, r4⟩ := X.removeBE_some x S1 id hm1
  rw [← hT] at r1 r2 r3 r4
  have hb1 : S1.bes = t.bes.modify id (fun b => { b with progress := 2, progressO := 2 }) := by rw [hS1]
  have hw1 : S1.world = t.world := by rw [hS1]
  have hmm : S1.beMap = t.beMap := by rw [hS1]
  rw [hdef]
  dsimp only
  have hb : T.bes = (t.bes.modify id (fun b => { b with progress := 2, progressO := 2 })).modify id (fun b => { b with removed := true }) := by
    rw [r2, hb1]
  refine ⟨r1.trans hw1, fun q => (r3 q).trans (by rw [hmm]), ?_, fun j hj => ?_, ?_⟩
  · rw [Array.size_modify, hb]; simp
  · rw [X.bes_modify_ne _ _ _ _ hj, hb, X.bes_modify_ne _ _ _ _ hj, X.bes_modify_ne _ _ _ _ hj]
  · have h1 : id < (t.bes.modify id (fun b => { b with progress := 2, progressO := 2 })).size := by simpa using hid
    have hT1 : id < T.bes.size := by rw [hb]; simpa using hid
    have e1 := X.bes_modify_self T.bes id (fun b => { b with removed := true }) hT1
    have e2 : T.bes[id]! = ({ (t.bes[id]!) with progress := 2, progressO := 2, removed := true } : BE) := by
      rw [hb, X.bes_modify_self _ _ _ h1, X.bes_modify_self _ _ _ hid]
    rw [e1, e2]


theorem beAt_of_live (t : St) (q : Pos) (id : Nat) (hm : t.beMap q = some id) (hl : t.bes[id]!.removed = false) :
    t.beAt q = some t.bes[id]! := by
  unfold St.beAt; rw [hm]; simp [hl]

theorem ftC_qy (t : St) (id : Nat) (x : Pos) (hGP : GP t) (hmap : t.beMap x = some id)
    (hlive : t.bes[id]!.removed = false) (hid : id < t.bes.size) :
    Qy x t (ftC t id x) ∧ (ftC t id x).beAt x = none ∧ (ftC t id x).world = t.world := by
  obtain ⟨fw, fm, fs, fo, fi⟩ := ftC_facts t id x hmap hid
  have hpos : t.bes[id]!.pos = x := hGP x _ (beAt_of_live t x id hmap hlive)
  have hnone : (ftC t id x).beAt x = none := by
    unfold St.beAt; rw [fm x]; simp [updFun]
  have hother : ∀ q, q ≠ x → (ftC t id x).beAt q = t.beAt q := by
    intro q hq
    unfold St.beAt
    rw [fm q]
    simp only [updFun, hq, if_false]
    cases hm : t.beMap q with
    | none => rfl
    | some j =>
      by_cases hj : j = id
      · subst hj
        exfalso
        have := hGP q _ (beAt_of_live t q j hm hlive)
        rw [hpos] at this; exact hq this.symm
      · simp only [fo j hj]
  refine ⟨⟨fun q => by rw [fw]; exact CR_refl _, hother, Or.inl hnone, ?_, ?_, ?_⟩, hnone, fw⟩
  · exact fs
  · intro q; rw [fm q]; by_cases hq : q = x
    · subst hq; exact Or.inl (by simp [updFun])
    · exact Or.inr (by simp [updFun, hq])
  · intro j hj
    by_cases hjj : j = id
    · subst hjj; rw [fi]
    · rw [fo j hjj]

end UM.Speed.Ret

namespace UM.Speed.Ret
open UM UM.Speed

theorem frame_chunkRest (m : Nat) (site : Site) (p : Pos) (st : BS) (fl : Nat) (old : BS) :
    Pres Frame (chunkRest m site p st fl old) := by
  have P := frameTickOK.toPrimOK
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := engP P m
  unfold chunkRest
  repeat' pres_step P

theorem frame_setBlockRest (m : Nat) (p : Pos) (st : BS) (fl : Nat) (lim : Int) (r : Option BS) :
    Pres Frame (setBlockRest m p st fl lim r) := by
  have P := frameTickOK.toPrimOK
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := engP P m
  unfold setBlockRest
  repeat' pres_step P

theorem frame_sb (n : Nat) (site : Site) (p : Pos) (st : BS) (fl : Nat) (lim : Int) (s : St) :
    Frame s ((setBlock n site p st fl lim).run s).2 :=
  (engP frameTickOK.toPrimOK n).1 site p st fl lim s

theorem frame_aar (n : Nat) (u : Upd) (s : St) : Frame s ((addAndRun n u).run s).2 :=
  (engP frameTickOK.toPrimOK n).2.2.2.2.2.2.2.2.2.1 u s

theorem frame_mb (n : Nat) (p : Pos) (dir : Dir) (sticky ext : Bool) (s : St) :
    Frame s ((moveBlocks n p dir sticky ext).run s).2 :=
  (engP frameTickOK.toPrimOK n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p dir sticky ext s

theorem frame_ft (n id : Nat) (s : St) : Frame s ((beFinalTick n id).run s).2 :=
  (engP frameTickOK.toPrimOK n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 id s

theorem frame_oos {a b : St} (h : Frame a b) (ha : a.oos.isSome = true) : b.oos.isSome = true := h.2.2 ha

theorem zeroTicks_cons_write (T : St) (x : Pos) (old st : BS) (fl lim : Nat) :
    zeroTicks { T with log := Change.write x old st Site.finalTickPlace :: T.log } = zeroTicks T + 1 := by
  unfold zeroTicks
  simp [List.filter_cons, Change.isZeroTick]

theorem sb_zero (k : Nat) (x : Pos) (st : BS) (fl : Nat) (lim : Int) (T : St) (hne : T.world x ≠ st) :
    ((setBlock k .finalTickPlace x st fl lim).run T).2.oos.isSome = true ∨
      zeroTicks T < zeroTicks ((setBlock k .finalTickPlace x st fl lim).run T).2 := by
  cases k with
  | zero =>
    left; rw [setBlock.eq_1]; exact outOfFuel_oos (α := Bool) T
  | succ k1 =>
  rw [setBlock_eq]
  cases k1 with
  | zero =>
    left
    rw [chunkSet.eq_1]
    show ((setBlockRest 0 x st fl lim none).run ((outOfFuel : M (Option BS)).run T).2).2.oos.isSome = true
    exact outOfFuel_oos (α := Option BS) T
  | succ m =>
    right
    have hn : ¬ (T.world x == st) = true := by simpa using hne
    obtain ⟨W, hW⟩ : ∃ W : St, W = ({ T with world := updFun T.world x st, log := Change.write x (T.world x) st Site.finalTickPlace :: T.log } : St) := ⟨_, rfl⟩
    have e1 : (chunkSet (m+1) Site.finalTickPlace x st fl).run T =
        (chunkRest m Site.finalTickPlace x st fl (T.world x)).run W := by
      rw [chunkSet_eqD]
      have e0 : ∀ (f : BS → M (Option BS)), ((getS x >>= f).run T) = (f (T.world x)).run T := fun f => rfl
      rw [e0, if_neg hn, hW]
      rfl
    have e : ((chunkSet (m+1) Site.finalTickPlace x st fl >>= fun r => setBlockRest (m+1) x st fl lim r).run T) =
        (setBlockRest (m+1) x st fl lim ((chunkRest m Site.finalTickPlace x st fl (T.world x)).run W).1).run
          ((chunkRest m Site.finalTickPlace x st fl (T.world x)).run W).2 := by
      show (setBlockRest (m+1) x st fl lim ((chunkSet (m+1) Site.finalTickPlace x st fl).run T).1).run
          ((chunkSet (m+1) Site.finalTickPlace x st fl).run T).2 = _
      rw [e1]
    rw [e]
    have f1 := frame_chunkRest m Site.finalTickPlace x st fl (T.world x) W
    have f2 := frame_setBlockRest (m+1) x st fl lim ((chunkRest m Site.finalTickPlace x st fl (T.world x)).run W).1
      ((chunkRest m Site.finalTickPlace x st fl (T.world x)).run W).2
    have z1 := zeroTicks_mono f1.1
    have z2 := zeroTicks_mono f2.1
    have z0 : zeroTicks W = zeroTicks T + 1 := by rw [hW]; exact zeroTicks_cons_write T x _ st fl 0
    omega

end UM.Speed.Ret

namespace UM.Speed.Ret
open UM UM.Speed

def Fin (x : Pos) (a b : St) : Prop :=
  (∀ q, q ≠ x → CR (a.world q) (b.world q) ∧ a.beAt q = b.beAt q) ∧ b.world x = .air ∧ b.beAt x = none ∧ Rm a b

theorem CR_air_l {y : BS} (h : CR .air y) : y = .air := by
  rcases h with h | ⟨e, c⟩ | ⟨_, h⟩
  · exact h.symm
  · simp [BS.btype] at e c
  · exact h

theorem fin_of {t S s1 Sc : St} (x : Pos) (hq : Qy x t S) (hSx : S.beAt x = none) (hS : S.world = t.world)
    (hW : X.Wst x BS.air S s1) (hQ : X.Qx s1 Sc) : Fin x t Sc := by
  obtain ⟨w1, b1, m1, -⟩ := hW
  have hb : ∀ q, s1.beAt q = S.beAt q := by
    intro q; unfold St.beAt; rw [b1, m1]
  refine ⟨fun q hqx => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have := hQ.1.2.2 q
    rw [w1, hS] at this
    simpa [updFun, hqx] using this
  · rw [hQ.1.2.1 q, hb q, hq.2.1 q hqx]
  · have := hQ.1.2.2 x
    rw [w1] at this
    simp [updFun] at this
    exact CR_air_l this
  · rw [hQ.1.2.1 x, hb x, hSx]
  · exact hq.2.2.2.trans (by
      refine Rm.trans ⟨by rw [b1], fun q => Or.inr (by rw [m1]), fun id _ => by rw [b1]⟩ (qx_rm hQ))

theorem ftAfter_mv (k : Nat) (be : BE) (S : St) (sg : Bool) (fg : Dir) (h : S.world be.pos = .moving sg fg) :
    (ftAfter k be).run S = (ftMid k be).run S := by
  unfold ftAfter
  show (match S.world be.pos with | .moving .. => ftMid k be | _ => pure ()).run S = _
  rw [h]

theorem ftAfter_nm (k : Nat) (be : BE) (S : St) (h : (S.world be.pos).isMoving = false) :
    (ftAfter k be).run S = ((), S) := by
  unfold ftAfter
  show (match S.world be.pos with | .moving .. => ftMid k be | _ => pure ()).run S = _
  cases hh : S.world be.pos with
  | moving a b => rw [hh] at h; simp [BS.isMoving] at h
  | _ => rfl

theorem ftC_log (t : St) (id : Nat) (x : Pos) : (ftC t id x).log = t.log := by
  unfold ftC
  have := q_removeBlockEntity x { t with bes := t.bes.modify id (fun b => { b with progress := 2, progressO := 2 }) }
  exact this.2.1


theorem ft_spec (k : Nat) (t : St) (id : Nat) (x : Pos) (hgs : GS t) (hmap : t.beMap x = some id)
    (hlive : t.bes[id]!.removed = false) :
    ((beFinalTick (k+1) id).run t).2.oos.isSome = true ∨
      zeroTicks t < zeroTicks ((beFinalTick (k+1) id).run t).2 ∨
      ((beFinalTick (k+1) id).run t).2 = t ∨ Fin x t ((beFinalTick (k+1) id).run t).2 := by
  have hid : id < t.bes.size := hgs.sz x id hmap
  have hbeAt := beAt_of_live t x id hmap hlive
  have hpos : t.bes[id]!.pos = x := hgs.gp x _ hbeAt
  have hmv : t.bes[id]!.moved.isMoving = false := hgs.mo id hid
  have hwx : (t.world x).isMoving = true := hgs.gm x (by rw [hbeAt]; simp)
  rw [ft_eq, ftBody_run]
  by_cases hc : ¬ (t.bes[id]!.hasLevel && decide (t.bes[id]!.progressO < 2)) = true
  · rw [if_neg hc]; right; right; left; rfl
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
    · right; right; right
      have hQ2 := (X.SQ.all k).addAndRun (Upd.simple x BS.air.btype)
        ((setBlock k Site.finalTick x BS.air 3 512).run S).2 trivial
      exact fin_of x hq hSx hSw hW (hQ.trans hQ2)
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
