import UM.Speed.P2KBase
import UM.Speed.Final
import UM.Speed.P2Ret
import UM.Speed.InvLow

/-! ## (from P2KRetA) -/
/-
  UM.Speed.P2KRetA : K-version of AV_rel with weight-neutral vanishing cells (`NW`), and the retraction prefix
  with the bookkeeping the class accounting needs (block type of the retracting base, NW of the head cell).
-/

namespace UM.Speed.Ret
open UM UM.Speed

/-- the cell contributes no weight to a piston looking at it. -/
def NW (V : View) (z : Pos) : Prop :=
  ∀ s f b, V.world z = .moving s f → V.be z = some b → (b.source = true ∨ b.extending = false ∨ realBS b.moved = false)

theorem NW_nm {V : View} {z : Pos} (h : ∀ s f, V.world z ≠ .moving s f) : NW V z :=
  fun s f _ hw _ => absurd hw (h s f)

theorem NW_none {V : View} {z : Pos} (h : V.be z = none) : NW V z :=
  fun _ _ b _ hb => by rw [h] at hb; cases hb

theorem NW_air {V : View} {z : Pos} (h : V.world z = .air) : NW V z :=
  NW_nm (fun s f e => by rw [h] at e; cases e)

theorem cr_cell2W {Va Vb : View} (q : Pos) (hc : CR (Va.world q) (Vb.world q)) (hbq : Va.be q = Vb.be q)
    (hz : ∀ z, (CR (Va.world z) (Vb.world z) ∧ Va.be z = Vb.be z) ∨ NW Va z) :
    (Vb.real q = true → Va.real q = true) ∧ (Vb.real q = true → Va.w q ≤ Vb.w q) := by
  by_cases hm : ∃ s f, Vb.world q = .moving s f
  · obtain ⟨s, f, hy⟩ := hm
    have hx : Va.world q = .moving s f := by
      have := CR_moving hc (by rw [hy]; rfl); rw [hy] at this; exact this
    have e1 : Va.real q = Vb.real q := by simp [View.real, hx, hy, hbq]
    have e2 : Va.w q = Vb.w q := by simp [View.w, hx, hy, hbq]
    exact ⟨fun h => e1 ▸ h, fun _ => e2 ▸ Nat.le_refl _⟩
  · have hnm : ∀ s f, Vb.world q ≠ .moving s f := fun s f h => hm ⟨s, f, h⟩
    have hrb : Vb.real q = realBS (Vb.world q) := real_of_nonmoving _ _ hnm
    have hxy : Va.world q = Vb.world q ∨
        ((Va.world q).btype = (Vb.world q).btype ∧
          ((Va.world q).btype = .observer ∨ (Va.world q).btype = .lamp ∨ (Va.world q).btype = .noteBlock ∨ (Va.world q).btype = .trapdoor)) ∨
        (RA (Va.world q) ∧ Vb.world q = .air) := hc
    refine ⟨fun hr => ?_, fun hr => ?_⟩
    · rw [hrb] at hr
      rcases hxy with h | ⟨e, c⟩ | ⟨r, h⟩
      · rw [real_of_nonmoving _ _ (by rw [h]; exact hnm), h]; exact hr
      · obtain ⟨n1, n2, n3⟩ := cls_not_moving c
        rw [real_of_nonmoving _ _ n1]; exact n3
      · rw [h] at hr; simp [realBS] at hr
    · rw [hrb] at hr
      by_cases he : ∃ s f, Vb.world q = .piston s f true
      · obtain ⟨s, f, hy⟩ := he
        have hx : Va.world q = Vb.world q := by
          rcases hxy with h | ⟨e, c⟩ | ⟨r, h⟩
          · exact h
          · exfalso; rw [hy] at e; rcases c with c | c | c | c <;> rw [c] at e <;> cases s <;> simp [BS.btype] at e
          · rw [hy] at h; cases h
        rw [hy] at hx
        rcases hz (q.rel f 2) with ⟨hz1, hz2⟩ | hnc
        · by_cases hzm : ∃ s' f', Vb.world (q.rel f 2) = .moving s' f'
          · obtain ⟨s', f', hzy⟩ := hzm
            have hzx : Va.world (q.rel f 2) = Vb.world (q.rel f 2) := CR_moving hz1 (by rw [hzy]; rfl)
            have : Va.w q = Vb.w q := by
              simp only [View.w, hx, hy]
              rw [hzx, hz2]
            exact this ▸ Nat.le_refl _
          · have hzn : ∀ s' f', Va.world (q.rel f 2) ≠ .moving s' f' := by
              intro s' f' h
              have := CR_hasBE hz1 (by rw [h]; rfl)
              rw [h] at this
              exact hzm ⟨s', f', this⟩
            have h0 : Va.w q = 0 := by
              simp only [View.w, hx]
              cases hh : Va.world (q.rel f 2) with
              | moving s' f' => exact absurd hh (hzn s' f')
              | _ => simp
            omega
        · have h0 : Va.w q = 0 := by
            simp only [View.w, hx]
            cases hh : Va.world (q.rel f 2) with
            | moving s' f' =>
              cases hb : Va.be (q.rel f 2) with
              | none => simp
              | some b =>
                have := hnc s' f' b hh hb
                rcases this with h | h | h <;> simp [h]
            | _ => simp
          omega
      · have h0 : Va.w q = 0 := by
          apply w_zero_of
          · intro s f h
            rcases hxy with h' | ⟨e, c⟩ | ⟨r, h'⟩
            · rw [h] at h'; exact hnm s f h'.symm
            · rw [h] at e c; simp [BS.btype] at e c
            · rw [h] at r; rcases r with r | ⟨a, b, c, r⟩ | ⟨a, b, r⟩ <;> cases r
          · intro s f h
            rcases hxy with h' | ⟨e', c⟩ | ⟨r, h'⟩
            · rw [h] at h'; exact he ⟨s, f, h'.symm⟩
            · rw [h] at c; cases s <;> simp [BS.btype] at c
            · rw [h'] at hr; simp [realBS] at hr
        omega


theorem cr_cell2KW (k : BType → Bool) {Va Vb : View} (q : Pos) (hc : CR (Va.world q) (Vb.world q))
    (hbq : Va.be q = Vb.be q)
    (hz : ∀ z, (CR (Va.world z) (Vb.world z) ∧ Va.be z = Vb.be z) ∨ NW Va z) :
    (Vb.realK k q = true → Va.realK k q = true) ∧ (Vb.realK k q = true → Va.w q ≤ Vb.w q) :=
  ⟨fun h => realK_of_cr hc hbq h, fun h => (cr_cell2W q hc hbq hz).2 (realK_real h)⟩

/-- all cells but `p` change quietly or become empty (weight-neutrally); the cell `p` is edited. -/
theorem AVK_rel (k : BType → Bool) (Va Vb : View) (p : Pos) (G : Nat)
    (hrel : ∀ q, q ≠ p → (CR (Va.world q) (Vb.world q) ∧ Va.be q = Vb.be q) ∨
      (Vb.world q = .air ∧ Vb.be q = none ∧ NW Va q))
    (hp0 : NW Va p)
    (hp : Vb.realK k p = true → Va.realK k p = true ∧ Va.w p + G ≤ Vb.w p)
    (hG : 0 < G → Vb.realK k p = true) : AVK k 0 G Va Vb := by
  have h1 : ∀ q, Vb.realK k q = true → Va.realK k q = true := by
    intro q hq
    by_cases hqp : q = p
    · subst hqp; exact (hp hq).1
    · rcases hrel q hqp with ⟨hc, hb⟩ | ⟨hw, _, _⟩
      · exact realK_of_cr hc hb hq
      · simp [View.realK, real_air hw] at hq
  by_cases hnl : ∀ q, Va.realK k q = true → Vb.realK k q = true
  · refine AVK_pt k Va Vb p G h1 ?_ hG
    intro q hq
    by_cases hqp : q = p
    · subst hqp; simp; exact (hp hq).2
    · simp only [hqp, ite_false, Nat.add_zero]
      have hz : ∀ z, (CR (Va.world z) (Vb.world z) ∧ Va.be z = Vb.be z) ∨ NW Va z := by
        intro z
        by_cases hzp : z = p
        · subst hzp; exact Or.inr hp0
        · rcases hrel z hzp with h | ⟨_, _, h⟩
          · exact Or.inl h
          · exact Or.inr h
      rcases hrel q hqp with ⟨hc, hb⟩ | ⟨hw, _, _⟩
      · exact (cr_cell2KW k q hc hb hz).2 hq
      · simp [View.realK, real_air hw] at hq
  · have : ∃ q, Va.realK k q = true ∧ ¬ Vb.realK k q = true := by
      refine Classical.byContradiction fun hc => hnl fun q hq => ?_
      refine Classical.byContradiction fun hq' => hc ⟨q, hq, hq'⟩
    obtain ⟨q, hq, hq'⟩ := this
    exact AVK_loss k Va Vb q 0 G h1 hq (by simpa using hq')

end UM.Speed.Ret

/-! ## (from P2KRetB) -/
/-
  UM.Speed.P2KRetB : finalTick of an active block entity, the retraction prefix with NW / class bookkeeping.
-/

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

/-! ## (from P2KRetC) -/
/-
  UM.Speed.P2KRetC : Rv (relation to the start, vanishing cells weight-neutral), KeepK, PreK, and the
  retraction prefix with the bookkeeping for the class accounting.
-/

namespace UM.Speed.Ret
open UM UM.Speed

/-- a mapped live block entity carries a level (true for every reachable state). -/
def HasLv (s : St) : Prop :=
  ∀ p id, s.beMap p = some id → s.bes[id]!.removed = false → s.bes[id]!.hasLevel = true

theorem act_of_beAt {s : St} (hgs : GS s) (hLow : LowOK s) (hLv : HasLv s) {c : Pos} {b : BE}
    (h : s.beAt c = some b) : b.hasLevel = true ∧ b.progressO < 2 := by
  obtain ⟨j, hm, hl, hb⟩ := beAt_some_live s c b h
  have hj := hgs.sz c j hm
  have := hLow j hj hl
  rw [← hb]
  exact ⟨hLv c j hm hl, by omega⟩

theorem nw_of_src {s : St} {c : Pos} {b : BE} (h : s.beAt c = some b) (hs : b.source = true) : NW s.view c := by
  intro s' f' b' _ hb
  have : s.view.be c = some b.v := by simp [St.view, h]
  rw [this] at hb
  cases hb
  left; exact hs

theorem nw_of_beAt_none {s : St} {c : Pos} (h : s.beAt c = none) : NW s.view c :=
  NW_none (by simp [St.view, h])

theorem getBE_run_none (c : Pos) (s : St) (h : ((getBE c).run s).1 = none) : s.beAt c = none := by
  unfold getBE at h
  rw [X.getA'] at h
  cases hm : s.beMap c with
  | none => unfold St.beAt; simp [hm]
  | some j =>
    simp only [hm] at h
    by_cases hr : s.bes[j]!.removed = true
    · unfold St.beAt; simp [hm, hr]
    · simp [hr] at h

theorem nw_fwd {a b : St} {q : Pos} (hc : CR (a.world q) (b.world q)) (he : a.beAt q = b.beAt q)
    (h : NW a.view q) : NW b.view q := by
  intro s f b' hw hb
  have hx : a.view.world q = .moving s f := by
    have := CR_moving hc (by show (b.world q).isMoving = true; rw [show b.world q = .moving s f from hw]; rfl)
    rw [show b.world q = .moving s f from hw] at this; exact this
  exact h s f b' hx (by simp only [St.view] at hb ⊢; rw [he]; exact hb)

theorem nw_bwd {a b : St} {q : Pos} (hc : CR (a.world q) (b.world q)) (he : a.beAt q = b.beAt q)
    (h : NW b.view q) : NW a.view q := by
  intro s f b' hw hb
  have hx : b.view.world q = .moving s f := by
    have := X.CR_from_moving hc (by show (a.world q).isMoving = true; rw [show a.world q = .moving s f from hw]; rfl)
    show b.world q = _
    rw [this]; exact hw
  exact h s f b' hx (by simp only [St.view] at hb ⊢; rw [← he]; exact hb)

/-- cell-wise relation to the start: quiet, or emptied by a weight-neutral removal (cell `p` excepted). -/
def Rv (p : Pos) (a b : St) : Prop :=
  ∀ q, q ≠ p → (CR (a.world q) (b.world q) ∧ a.beAt q = b.beAt q) ∨
    (b.world q = .air ∧ b.beAt q = none ∧ NW a.view q)

theorem Rv.trans {p : Pos} {a b c : St} (h1 : Rv p a b) (h2 : Rv p b c) : Rv p a c := by
  intro q hq
  rcases h1 q hq with ⟨c1, e1⟩ | ⟨w1, n1, v1⟩
  · rcases h2 q hq with ⟨c2, e2⟩ | ⟨w2, n2, v2⟩
    · exact Or.inl ⟨CR_trans c1 c2, e1.trans e2⟩
    · exact Or.inr ⟨w2, n2, nw_bwd c1 e1 v2⟩
  · rcases h2 q hq with ⟨c2, e2⟩ | ⟨w2, n2, v2⟩
    · refine Or.inr ⟨?_, ?_, v1⟩
      · rw [w1] at c2; exact CR_air_l c2
      · rw [← e2]; exact n1
    · exact Or.inr ⟨w2, n2, v1⟩

theorem Rv.of_qx (p : Pos) {a b : St} (h : X.Qx a b) : Rv p a b :=
  fun q _ => Or.inl ⟨h.1.2.2 q, (h.1.2.1 q).symm⟩

theorem Rv.of_fin {p x : Pos} {a b : St} (hx : x ≠ p) (h : Fin x a b) (hnw : NW a.view x) : Rv p a b := by
  intro q hq
  by_cases hqx : q = x
  · subst hqx; exact Or.inr ⟨h.2.1, h.2.2.1, hnw⟩
  · exact Or.inl (h.1 q hqx)

/-- what a step keeps of the piston cell. -/
def KeepK (p : Pos) (a b : St) : Prop := Rv p a b ∧ b.world p = a.world p ∧ b.beAt p = a.beAt p

theorem KeepK.refl (p : Pos) (a : St) : KeepK p a a :=
  ⟨fun _ _ => Or.inl ⟨CR_refl _, rfl⟩, rfl, rfl⟩

theorem KeepK.trans {p : Pos} {a b c : St} (h1 : KeepK p a b) (h2 : KeepK p b c) : KeepK p a c :=
  ⟨Rv.trans h1.1 h2.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem KeepK.of_qx {p : Pos} {a b : St} (h : X.Qx a b) (hm : (a.world p).isMoving = true) : KeepK p a b :=
  ⟨Rv.of_qx p h, X.CR_from_moving (h.1.2.2 p) hm, h.1.2.1 p⟩

theorem KeepK.of_qs {p : Pos} {a b : St} (h : Qs a b) (hm : (a.world p).isMoving = true) : KeepK p a b :=
  ⟨fun q _ => Or.inl ⟨h.2.2 q, (h.2.1 q).symm⟩, X.CR_from_moving (h.2.2 p) hm, h.2.1 p⟩

theorem KeepK.of_fin {p x : Pos} {a b : St} (hx : x ≠ p) (h : Fin x a b) (hnw : NW a.view x)
    (hm : (a.world p).isMoving = true) : KeepK p a b :=
  ⟨Rv.of_fin hx h hnw, X.CR_from_moving (h.1 p (Ne.symm hx)).1 hm, (h.1 p (Ne.symm hx)).2.symm⟩

structure PreK (sticky : Bool) (dir : Dir) (p : Pos) (s t : St) : Prop where
  pre : Pre sticky dir p s t
  rv : Rv p s t
  bpk : ∃ be, t.beAt p = some be ∧ be.progress = 0 ∧ realBS be.moved = true ∧
    be.moved.btype = (BS.piston sticky dir false).btype
  nwf : NW s.view (p.rel dir)

theorem r1_specK (n : Nat) (dir : Dir) (p : Pos) (s : St) (hgs : GS s) (hLow : LowOK s) (hLv : HasLv s) :
    let t1 := ((retA n dir p).run s).2
    t1.oos.isSome = true ∨ zeroTicks s < zeroTicks t1 ∨ (X.Qx s t1 ∧ NW s.view (p.rel dir)) ∨
      (Fin (p.rel dir) s t1 ∧ NW s.view (p.rel dir)) := by
  intro t1
  have e : t1 = ((match ((getBE (p.rel dir)).run s).1 with
        | some id => beFinalTick n id
        | none => pure () : M Unit).run ((getBE (p.rel dir)).run s).2).2 := rfl
  rw [e]
  obtain ⟨o, s', hG⟩ : ∃ o s', (getBE (p.rel dir)).run s = (o, s') := ⟨_, _, rfl⟩
  rw [hG]
  cases o with
  | none =>
    right; right; left
    have := X.Sq_getBE (p.rel dir) s trivial
    rw [hG] at this
    exact ⟨this, nw_of_beAt_none (getBE_run_none _ s (by rw [hG]))⟩
  | some id =>
    have hs := getBE_run_some (p.rel dir) s id (by rw [hG])
    rw [hG] at hs
    obtain ⟨hm, hl, hs'⟩ := hs
    rw [hs']
    have hba := beAt_of_live s _ id hm hl
    cases n with
    | zero =>
      left
      show ((beFinalTick 0 id).run s).2.oos.isSome = true
      rw [beFinalTick.eq_1]; exact outOfFuel_oos (α := Unit) s
    | succ k =>
      rcases ft_specK k s id (p.rel dir) hgs hm hl (act_of_beAt hgs hLow hLv hba) with h | h | ⟨h, hsrc⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · right; right; right; exact ⟨h, nw_of_src hba hsrc⟩

theorem prefix_specK (n : Nat) (sticky : Bool) (dir : Dir) (e : Bool) (p : Pos) (b1 : Nat) (s : St)
    (hgs : GS s) (hLow : LowOK s) (hLv : HasLv s) (hst : s.world p = BS.piston sticky dir e) :
    let t1 := ((retA n dir p).run s).2
    let t2 := ((retP2a n sticky dir p).run t1).2
    let t3 := ((retP2b sticky dir p b1).run t2).2
    let t4 := ((retP3 n sticky dir p).run t3).2
    (t1.oos.isSome = true ∨ zeroTicks s < zeroTicks t1) ∨ t2.oos.isSome = true ∨ PreK sticky dir p s t4 := by
  intro t1 t2 t3 t4
  have hcp : p.rel dir ≠ p := rel_ne_self' p dir
  have h1 : (t1.oos.isSome = true ∨ zeroTicks s < zeroTicks t1) ∨
      (GS t1 ∧ Rv p s t1 ∧ (∀ q, q ≠ p → q ≠ p.rel dir → CR (s.world q) (t1.world q) ∧ s.beAt q = t1.beAt q) ∧
        CR (s.world p) (t1.world p) ∧ NW s.view (p.rel dir)) := by
    rcases r1_specK n dir p s hgs hLow hLv with h | h | ⟨h, hnw⟩ | ⟨h, hnw⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · right
      refine ⟨(Qy.of_Qx (p.rel dir) h).gs hgs, Rv.of_qx p h, fun q _ _ => ⟨h.1.2.2 q, (h.1.2.1 q).symm⟩, h.1.2.2 p, hnw⟩
    · right
      exact ⟨h.gs hgs, Rv.of_fin hcp h hnw, fun q _ hq => h.1 q hq, (h.1 p (Ne.symm hcp |> fun h' => by exact fun hh => hcp hh.symm)).1, hnw⟩
  rcases h1 with h1 | ⟨hgs1, hrl1, hk1, hcr1, hnw1⟩
  · exact Or.inl h1
  have hb : (t1.world p).hasBE = false := by rw [hst] at hcr1; exact cr_piston_hasBE hcr1
  have hr2 : t2.oos.isSome = true ∨ (GS t3 ∧ t3.world = t2.world ∧ t3.world p = BS.moving sticky dir ∧
      (∀ q, q ≠ p → CR (t1.world q) (t3.world q) ∧ t1.beAt q = t3.beAt q) ∧
      t3.beAt p = some (newB p sticky dir (BS.piston sticky (Dir.from3d (b1 &&& 7)) false) dir false true)) :=
    r2_spec n sticky dir p b1 t1 hgs1 hb
  rcases hr2 with h2 | ⟨hgs3, hw3, hwp3, hcr3, hbp3⟩
  · exact Or.inr (Or.inl h2)
  right; right
  have hq34 : X.Qx t3 t4 := by
    have := X.Sq0_bind (m := updateNeighborsAt n p .moving)
      (f := fun _ => updateNeighbourShapes n (BS.moving sticky dir) p 2 512)
      ((X.SQ.all n).updateNeighborsAt p .moving) (fun _ => (X.SQ.all n).updateNeighbourShapes _ _ _ _) t3 trivial
    exact this
  have hgs4 : GS t4 := (Qy.of_Qx (p.rel dir) hq34).gs hgs3
  have hrv : Rv p s t4 :=
    Rv.trans hrl1 (Rv.trans (fun q hq => Or.inl ⟨(hcr3 q hq).1, (hcr3 q hq).2⟩) (Rv.of_qx p hq34))
  have hpre : Pre sticky dir p s t4 := by
    refine ⟨hgs4, ?_, ?_, ?_, ?_⟩
    · intro q hq
      rcases hrv q hq with h | ⟨w, n, _⟩
      · exact Or.inl h
      · exact Or.inr ⟨w, n⟩
    · intro q hq hqc
      obtain ⟨a1, a2⟩ := hk1 q hq hqc
      obtain ⟨b1', b2⟩ := hcr3 q hq
      exact ⟨CR_trans a1 (CR_trans b1' (hq34.1.2.2 q)), a2.trans (b2.trans (hq34.1.2.1 q).symm)⟩
    · have := hq34.1.2.2 p
      rw [hwp3] at this
      exact X.CR_from_moving this rfl
    · refine ⟨newB p sticky dir (BS.piston sticky (Dir.from3d (b1 &&& 7)) false) dir false true, ?_, rfl, rfl⟩
      rw [hq34.1.2.1 p]; exact hbp3
  refine ⟨hpre, hrv, ⟨newB p sticky dir (BS.piston sticky (Dir.from3d (b1 &&& 7)) false) dir false true, ?_, rfl, rfl, ?_⟩, hnw1⟩
  · rw [hq34.1.2.1 p]; exact hbp3
  · cases sticky <;> rfl

theorem prefix_specK' (n : Nat) (sticky : Bool) (dir : Dir) (e : Bool) (p : Pos) (b1 : Nat) (s : St)
    (hgs : GS s) (hLow : LowOK s) (hLv : HasLv s) (hst : s.world p = BS.piston sticky dir e) (t1 t2 t3 t4 : St)
    (h1 : t1 = ((retA n dir p).run s).2) (h2 : t2 = ((retP2a n sticky dir p).run t1).2)
    (h3 : t3 = ((retP2b sticky dir p b1).run t2).2) (h4 : t4 = ((retP3 n sticky dir p).run t3).2) :
    (t1.oos.isSome = true ∨ zeroTicks s < zeroTicks t1) ∨ t2.oos.isSome = true ∨ PreK sticky dir p s t4 := by
  subst h1 h2 h3 h4
  exact prefix_specK n sticky dir e p b1 s hgs hLow hLv hst

end UM.Speed.Ret

/-! ## (from P2KRetD) -/
/-
  UM.Speed.P2KRetD : the retraction assembly for the class accounting (K versions of P2RetFinal's
  av_of_rl / exit_ok / pull_goal / tailR_goal / tail_sticky / tail_nonsticky).
-/

namespace UM.Speed.Ret
open UM UM.Speed

/-- the goal of one retraction event. -/
def RetGoal (s E : St) : Prop :=
  ∃ M, MovesOK M ∧ ∀ kk : BType → Bool, PK kk → AcctK kk (sumK kk M) M.length 0 s E

theorem sumK_rec (kk : BType → Bool) (T : List Pos) (t : St) :
    sumK kk (if T = [] then [] else [T.map t.get]) = (T.filter (fun x => kk (t.world x).btype)).length := by
  by_cases hS : T = []
  · simp [hS, sumK]
  · rw [if_neg hS]
    simp [sumK, List.filter_map, Function.comp_def, St.get]

theorem len_rec (T : List Pos) (t : St) :
    (if T = [] then [] else [T.map t.get] : List (List BS)).length = (if T = [] then 0 else 1) := by
  by_cases hS : T = [] <;> simp [hS]

theorem movesOK_rec (T : List Pos) (t : St) (hlen : T.length ≤ 12) :
    MovesOK (if T = [] then [] else [T.map t.get]) := by
  intro m hm
  by_cases hS : T = []
  · rw [if_pos hS] at hm; cases hm
  · rw [if_neg hS] at hm
    have : m = T.map t.get := List.mem_singleton.1 hm
    subst this
    exact ⟨fun h => hS (List.map_eq_nil_iff.1 h), by simpa using hlen⟩

theorem nw_of_rv {p q : Pos} {a b : St} (hq : q ≠ p) (h : Rv p a b) (hn : NW a.view q) : NW b.view q := by
  rcases h q hq with ⟨hc, he⟩ | ⟨hw, _, _⟩
  · exact nw_fwd hc he hn
  · exact NW_air hw

theorem av_of_rvK (kk : BType → Bool) (hk : PK kk) {sticky : Bool} {dir : Dir} {e : Bool} {p : Pos} {s E : St}
    (hst : s.world p = BS.piston sticky dir e) (hrl : Rv p s E)
    (hwp : E.world p = .moving sticky dir)
    (hbp : ∃ be, E.beAt p = some be ∧ be.progress = 0 ∧ realBS be.moved = true ∧
      be.moved.btype = (BS.piston sticky dir false).btype) :
    AVK kk 0 (3 - s.view.w p) s.view E.view := by
  obtain ⟨be, hbe, hprog, hreal, hty⟩ := hbp
  have hh := hw_moving E p sticky dir be hwp hbe
  refine AVK_rel kk s.view E.view p (3 - s.view.w p) ?_ ?_ ?_ ?_
  · intro q hq
    rcases hrl q hq with ⟨hc, hbq⟩ | ⟨hw, hn, hnw⟩
    · left; exact ⟨hc, by simp [St.view, hbq]⟩
    · right; exact ⟨hw, by simp [St.view, hn], hnw⟩
  · exact NW_nm (fun s' f' h => by simp [St.view, hst] at h)
  · intro hr
    have hreal' : s.view.real p = true := pw_real_piston sticky dir e s.view p (by simpa [St.view] using hst)
    have hblk : s.view.blk p = BS.piston sticky dir e :=
      (blk_nm s.view p (by intro a b h'; simp [St.view, hst] at h')).trans (by simpa [St.view] using hst)
    refine ⟨realK_of hreal' (by rw [hblk]; exact pk_cls hk sticky dir e), ?_⟩
    rw [hh.1, hprog]
    have := w_le3 s.view p
    omega
  · intro _
    have hblk : E.view.blk p = be.moved := by
      unfold View.blk; simp [St.view, hwp, hbe, BE.v]
    refine realK_of (by rw [hh.2]; exact hreal) ?_
    rw [hblk, hty]; exact pk_cls hk sticky dir false

theorem exit_okK {sticky : Bool} {dir : Dir} {e : Bool} {p : Pos} {s t E : St}
    (hst : s.world p = BS.piston sticky dir e) (hF : Frame s E) (hpre : PreK sticky dir p s t)
    (hk : KeepK p t E) : RetGoal s E := by
  have hwp : E.world p = .moving sticky dir := by rw [hk.2.1]; exact hpre.pre.wp
  have hbp : ∃ be, E.beAt p = some be ∧ be.progress = 0 ∧ realBS be.moved = true ∧
      be.moved.btype = (BS.piston sticky dir false).btype := by
    obtain ⟨be, h1, h2, h3, h4⟩ := hpre.bpk
    exact ⟨be, by rw [hk.2.2]; exact h1, h2, h3, h4⟩
  refine ⟨[], movesOK_nil, fun kk hk' => ?_⟩
  show AcctK kk 0 0 0 s E
  refine (AcqK_iff kk 0 0 s E).2 ?_
  exact (AcqK_of_AVK hF (av_of_rvK kk hk' hst (Rv.trans hpre.rv hk.1) hwp hbp)).mono (by omega)

/-- [E2'] (same statement as `MbSplit'` of `P2Erase`): `MbSplit` with `BeOK` carried along. -/
theorem pull_goalK (hS : MbSplitB) (hC : MbCoreAVK') {n : Nat} {dir : Dir} {e : Bool} {p : Pos}
    {s t4 u tEnd : St} (hst : s.world p = BS.piston true dir e) (hpre : PreK true dir p s t4)
    (hq : X.Qx t4 u) (hw0 : s.view.w p = 0) (hFs : Frame s tEnd) (hoosE : tEnd.oos = none)
    (hE : tEnd = ((moveBlocks n p dir true false).run u).2) : RetGoal s tEnd := by
  have hgsu : GS u := (Qy.of_Qx (p.rel dir) hq).gs hpre.pre.gs
  have hkeep : KeepK p t4 u := KeepK.of_qx hq (by rw [hpre.pre.wp]; rfl)
  have hup : u.world p = .moving true dir := by rw [hkeep.2.1, hpre.pre.wp]
  have hum : (u.world p).isMoving = true := by rw [hup]; rfl
  cases n with
  | zero =>
    exfalso
    have := moveBlocks_zero p dir true false u
    rw [← hE, hoosE] at this; simp at this
  | succ m =>
    have hLive : LiveMv u := fun q hq' => hgsu.gm q hq'
    have hBeOK : BeOK u := ⟨fun q id h => hgsu.sz q id h,
      fun q id h hr => hgsu.gp q _ (beAt_of_live u q id h hr)⟩
    rcases hS m p dir true false u hLive hBeOK with h | ⟨hfalse, hq2⟩ | ⟨htrue, t1', r, hqs1, -, hl1, hb1, hres, hmc, hq2⟩
    · exfalso; rw [← hE, hoosE] at h; simp at h
    · exact exit_okK hst hFs hpre (KeepK.trans hkeep (by rw [hE]; exact KeepK.of_qs hq2 hum))
    · have hrlu : Rv p s u := Rv.trans hpre.rv (Rv.of_qx p hq)
      have hnair_u : ∀ q, u.world q ≠ .air → s.world q ≠ .air := by
        intro q hqa
        by_cases hqp : q = p
        · subst hqp; rw [hst]; intro h; cases h
        · rcases hrlu q hqp with ⟨hc, _⟩ | ⟨hw, _, _⟩
          · intro h; rw [h] at hc; exact hqa (CR_air_l hc)
          · exact absurd hw hqa
      have hnair_t1 : ∀ q, t1'.world q ≠ .air → u.world q ≠ .air := by
        intro q h hu; apply h
        have := hqs1.2.2 q; rw [hu] at this; exact CR_air_l this
      have hp1 : t1'.world p = .moving true dir := by
        have := X.CR_from_moving (hqs1.2.2 p) hum; rw [this, hup]
      have hpne : t1'.world p ≠ .air := by rw [hp1]; intro h; cases h
      have hC' := hC p dir true false r t1' hl1 hb1 hpne hres hmc
      obtain ⟨hAV0, -, -, -, -, hcov, -⟩ := hC'
      obtain ⟨hd0, hnd, hlen, -⟩ := resolve_facts t1' p dir false r hres
      refine ⟨if r.toPush = [] then [] else [r.toPush.map t1'.get], movesOK_rec _ _ hlen, fun kk hkk => ?_⟩
      have hAV := hAV0 kk hkk.1 hkk.2
      obtain ⟨be, hbe, hprog, hreal, hty⟩ := hpre.bpk
      have hbe_u : u.beAt p = some be := by rw [hkeep.2.2]; exact hbe
      have av1 : AVK kk 0 (3 - s.view.w p) s.view u.view :=
        av_of_rvK kk hkk hst hrlu hup ⟨be, hbe_u, hprog, hreal, hty⟩
      rw [hw0] at av1
      have av2 : AVK kk 0 0 u.view t1'.view := AVK_of_Qs kk hqs1
      have av4 : AVK kk 0 0 (((mbCore p dir true false r).run t1').2).view tEnd.view := by
        rw [hE]; exact AVK_of_Qs kk hq2
      have c1 := avCompK kk 0 (3 - 0) 0 0 s.view u.view t1'.view av1 av2 (fun q h => Or.inl (hnair_u q h))
      have c2 := avCompK kk _ _ _ _ s.view t1'.view _ c1 hAV
        (fun q h => Or.inl (hnair_u q (hnair_t1 q h)))
      have c3 := avCompK kk _ _ 0 0 s.view _ tEnd.view c2 av4 (by
        intro q h
        rcases hcov q h with h' | h'
        · exact Or.inl (hnair_u q (hnair_t1 q h'))
        · right
          have := X.CR_from_moving (hq2.2.2 q) h'
          show tEnd.world q ≠ BS.air
          rw [hE, this]
          intro hh; rw [hh] at h'; cases h')
      have hacq := AcqK_of_AVK hFs c3
      have hG0 : (if (false && r.toPush != [] && (t1'.world p == BS.piston true dir true)) = true then 3 else 0) = 0 := by
        simp
      rw [hG0] at hacq
      rw [AcqK_iff, sumK_rec, len_rec]
      refine (hacq.mono (G' := 3 * ((r.toPush.filter (fun x => kk (t1'.world x).btype)).length +
        (if r.toPush = [] then 0 else 1))) (by split <;> omega)).relaxS (by omega)

theorem tailR_goalK (hS : MbSplitB) (hC : MbCoreAVK') {n : Nat} {dir : Dir} {e : Bool} {p : Pos}
    {b0 : Nat} {s t4 u tEnd : St} {ms : BS} (hst : s.world p = BS.piston true dir e) (hpre : PreK true dir p s t4)
    (hq : X.Qx t4 u) (hw0 : s.view.w p ≠ 0 → False) (hFs : Frame s tEnd) (hoosE : tEnd.oos = none)
    (hE : tEnd = ((tailR n dir p b0 true ms).run u).2) : RetGoal s tEnd := by
  have hcp : p.rel dir ≠ p := rel_ne_self' p dir
  have hgsu : GS u := (Qy.of_Qx (p.rel dir) hq).gs hpre.pre.gs
  have hkeep : KeepK p t4 u := KeepK.of_qx hq (by rw [hpre.pre.wp]; rfl)
  have hup : u.world p = .moving true dir := by rw [hkeep.2.1, hpre.pre.wp]
  have hum : (u.world p).isMoving = true := by rw [hup]; rfl
  by_cases hcnd : (b0 != 1 || ms.isAir || !u.isPushable ms (p.rel dir 2) dir.opp false dir
     || (ms.pushReaction != .pushPull && ms.btype != .piston && ms.btype != .stickyPiston)) = true
  · rw [tailR_run_set n dir p b0 true ms u hcnd] at hE
    rcases sb_air n .removeBlock (p.rel dir) u hgsu with h | h
    · exfalso; rw [← hE, hoosE] at h; simp at h
    · rw [← hE] at h
      have hnwu : NW u.view (p.rel dir) :=
        nw_of_rv hcp (Rv.trans hpre.rv (Rv.of_qx p hq)) hpre.nwf
      exact exit_okK hst hFs hpre (KeepK.trans hkeep (KeepK.of_fin hcp h hnwu hum))
  · rw [tailR_run_move n dir p b0 true ms u hcnd] at hE
    have hw : s.view.w p = 0 := by
      by_cases h : s.view.w p = 0
      · exact h
      · exact (hw0 h).elim
    exact pull_goalK hS hC hst hpre hq hw hFs hoosE hE

theorem tail_stickyK (hS : MbSplitB) (hC : MbCoreAVK') {n : Nat} {dir : Dir} {e : Bool} {p : Pos}
    {b0 : Nat} {s t4 tEnd : St} (hst : s.world p = BS.piston true dir e) (hpre : PreK true dir p s t4)
    (r46 : s.view.w p ≠ 0 → ∃ b, t4.beAt (p.rel dir 2) = some b ∧ b.dir = dir ∧ b.extending = true ∧
      (t4.world (p.rel dir 2)).isMoving = true)
    (hact : ∀ j, t4.beMap (p.rel dir 2) = some j → t4.bes[j]!.removed = false →
      t4.bes[j]!.hasLevel = true ∧ t4.bes[j]!.progressO < 2)
    (hFs : Frame s tEnd) (hFs4 : Frame s t4) (hoosE : tEnd.oos = none) (hzE : zeroTicks tEnd = zeroTicks s)
    (hE : tEnd = ((tailS n dir p b0).run t4).2) : RetGoal s tEnd := by
  have htwo : p.rel dir 2 ≠ p := rel_ne_self p dir 2 (by decide)
  rw [tailS_eq] at hE
  by_cases hmv : (t4.world (p.rel dir 2)).isMoving = true
  · obtain ⟨a, f, hms⟩ : ∃ a f, t4.world (p.rel dir 2) = .moving a f := by
      cases h : t4.world (p.rel dir 2) <;> simp_all [BS.isMoving]
    rw [hms] at hE
    obtain ⟨o, t', hg⟩ : ∃ o t', (getBE (p.rel dir 2)).run t4 = (o, t') := ⟨_, _, rfl⟩
    cases o with
    | none =>
      have h1 : ((getBE (p.rel dir 2)).run t4).1 = none := by rw [hg]
      rw [tailM_none n dir p b0 a f t4 h1, hg] at hE
      have hq : X.Qx t4 t' := by
        have := X.Sq_getBE (p.rel dir 2) t4 trivial; rw [hg] at this; exact this
      refine tailR_goalK hS hC hst hpre hq (fun hw => ?_) hFs hoosE hE
      obtain ⟨b, hb, -, -, -⟩ := r46 hw
      obtain ⟨j, hm, hl, -⟩ := beAt_some_live t4 _ b hb
      have := getBE_run_live (p.rel dir 2) t4 j hm hl
      rw [hg] at this
      cases this
    | some j =>
      have h1 : ((getBE (p.rel dir 2)).run t4).1 = some j := by rw [hg]
      obtain ⟨hm, hl, ht'⟩ := getBE_run_some (p.rel dir 2) t4 j h1
      rw [tailM_some n dir p b0 a f t4 j h1 t4 ht'] at hE
      by_cases hce : (t4.bes[j]!.dir == dir && t4.bes[j]!.extending) = true
      · rw [if_pos hce] at hE
        cases n with
        | zero =>
          exfalso
          have : ((beFinalTick 0 j).run t4).2.oos.isSome = true := by
            rw [beFinalTick.eq_1]; exact outOfFuel_oos (α := Unit) t4
          rw [← hE, hoosE] at this; simp at this
        | succ k =>
          rcases ft_specK k t4 j (p.rel dir 2) hpre.pre.gs hm hl (hact j hm hl) with h | h | ⟨h, hsrc⟩
          · exfalso; rw [← hE, hoosE] at h; simp at h
          · exfalso
            have := zeroTicks_mono hFs4.1
            rw [← hE] at h; omega
          · refine exit_okK hst hFs hpre ?_
            rw [hE]
            exact KeepK.of_fin htwo h (nw_of_src (beAt_of_live t4 _ j hm hl) hsrc) (by rw [hpre.pre.wp]; rfl)
      · rw [if_neg hce] at hE
        refine tailR_goalK hS hC hst hpre (X.Qx.refl t4) (fun hw => ?_) hFs hoosE hE
        obtain ⟨b, hb, hdir, hext, -⟩ := r46 hw
        have h2 := beAt_of_live t4 _ j hm hl
        rw [hb] at h2
        have h3 : b = t4.bes[j]! := Option.some.inj h2
        apply hce
        rw [← h3, hdir, hext]
        simp [(beq_dir_iff dir dir).2 rfl]
  · have hnm : (t4.world (p.rel dir 2)).isMoving = false := by simpa using hmv
    rw [tailM_nm n dir p b0 _ hnm] at hE
    exact tailR_goalK hS hC hst hpre (X.Qx.refl t4) (fun hw => by obtain ⟨b, -, -, -, hm⟩ := r46 hw; exact hmv hm) hFs hoosE hE

theorem tail_nonstickyK {n : Nat} {dir : Dir} {e : Bool} {p : Pos} {b0 : Nat} {s t4 tEnd : St}
    (hst : s.world p = BS.piston false dir e) (hpre : PreK false dir p s t4)
    (hFs : Frame s tEnd) (hoosE : tEnd.oos = none)
    (hE : tEnd = ((retTail n false dir p b0).run t4).2) : RetGoal s tEnd := by
  have hcp : p.rel dir ≠ p := rel_ne_self' p dir
  rw [retTail_false] at hE
  have hE' : tEnd = ((setBlock n .removeBlock (p.rel dir) .air 3 512).run t4).2 := hE
  rcases sb_air n .removeBlock (p.rel dir) t4 hpre.pre.gs with h | h
  · exfalso; rw [← hE', hoosE] at h; simp at h
  · rw [← hE'] at h
    exact exit_okK hst hFs hpre (KeepK.of_fin hcp h (nw_of_rv hcp hpre.rv hpre.nwf) (by rw [hpre.pre.wp]; rfl))

end UM.Speed.Ret

/-! ## (from P2KRet) -/
/-
  UM.Speed.P2KRet : the retraction event for the class accounting (K version of `retFrom'`).
-/

namespace UM.Speed.Ret
open UM UM.Speed

def RetFactK3 : Prop :=
  ∀ n sticky dir e p b0 b1 (s : St), s.world p = BS.piston sticky dir e → Inv s → LowOK s → HasLv s →
    s.handling = true →
    s.oos = none → s.pistonSignal p dir = false → (b0 = 1 ∨ b0 = 2) →
    (pistonEv n sticky dir p b0 b1 |>.run s).2.oos = none →
    zeroTicks (pistonEv n sticky dir p b0 b1 |>.run s).2 = zeroTicks s →
    RetGoal s (pistonEv n sticky dir p b0 b1 |>.run s).2

theorem retFromK' : MbSplitB → MbCoreAVK' → RetFactK3 := by
  intro hS hC n sticky dir e p b0 b1 s hst hinv hLow hLv hh hoos hsig hb hres hz
  have hgs : GS s := GS_of_inv hinv
  have hF0 : Frame s ((pistonEv n sticky dir p b0 b1).run s).2 := by
    have := frame_ev (n+1) (BS.piston sticky dir e) p b0 b1 s
    rw [triggerEvent_piston] at this
    exact this
  obtain ⟨t1, h1⟩ : ∃ t1, t1 = ((retA n dir p).run s).2 := ⟨_, rfl⟩
  obtain ⟨t2, h2⟩ : ∃ t2, t2 = ((retP2a n sticky dir p).run t1).2 := ⟨_, rfl⟩
  obtain ⟨t3, h3⟩ : ∃ t3, t3 = ((retP2b sticky dir p b1).run t2).2 := ⟨_, rfl⟩
  obtain ⟨t4, h4⟩ : ∃ t4, t4 = ((retP3 n sticky dir p).run t3).2 := ⟨_, rfl⟩
  obtain ⟨tEnd, hT⟩ : ∃ tEnd, tEnd = ((retTail n sticky dir p b0).run t4).2 := ⟨_, rfl⟩
  have hEnd : ((pistonEv n sticky dir p b0 b1).run s).2 = tEnd := by
    rw [run_pistonEv_ret n sticky dir p b0 b1 s hsig hb, retBody_run, retRest_eq, hT, h4, h3, h2, h1]
    rfl
  rw [hEnd] at hres hz hF0 ⊢
  have F1 : Frame s t1 := by rw [h1]; exact frame_retA n dir p s
  have F2 : Frame t1 t2 := by rw [h2]; exact frame_retP2a n sticky dir p t1
  have F3 : Frame t2 t3 := by rw [h3]; exact frame_retP2b sticky dir p b1 t2
  have F4 : Frame t3 t4 := by rw [h4]; exact frame_retP3 n sticky dir p t3
  have F5 : Frame t4 tEnd := by rw [hT]; exact frame_retTail n sticky dir p b0 t4
  have noBad : ∀ t', Frame t' tEnd → (t'.oos.isSome = true ∨ zeroTicks s < zeroTicks t') → False := by
    intro t' hF hbad
    rcases hbad with hbad | hbad
    · have := hF.2.2 hbad; rw [hres] at this; simp at this
    · have := zeroTicks_mono hF.1; omega
  rcases prefix_specK' n sticky dir e p b1 s hgs hLow hLv hst t1 t2 t3 t4 h1 h2 h3 h4 with hb1 | hb2 | hpre
  · exact (noBad t1 (frame_trans F2 (frame_trans F3 (frame_trans F4 F5))) hb1).elim
  · exact (noBad t2 (frame_trans F3 (frame_trans F4 F5)) (Or.inl hb2)).elim
  · cases sticky
    · exact tail_nonstickyK hst hpre hF0 hres hT
    · have hFs4 : Frame s t4 := frame_trans F1 (frame_trans F2 (frame_trans F3 F4))
      have hE : tEnd = ((tailS n dir p b0).run t4).2 := by rw [hT, retTail_true]
      have r46 : s.view.w p ≠ 0 → ∃ b, t4.beAt (p.rel dir 2) = some b ∧ b.dir = dir ∧ b.extending = true ∧
          (t4.world (p.rel dir 2)).isMoving = true := by
        intro hw
        obtain ⟨b, hmov, hbv, hext, hdir⟩ := w_ne_zero_two s.view p true dir e (by simpa [St.view] using hst) hw
        have hbv' : (s.beAt (p.rel dir 2)).map BE.v = some b := hbv
        obtain ⟨be, hbe, hbeq⟩ : ∃ be, s.beAt (p.rel dir 2) = some be ∧ be.v = b := by
          cases h : s.beAt (p.rel dir 2) with
          | none => rw [h] at hbv'; cases hbv'
          | some be => rw [h] at hbv'; exact ⟨be, rfl, Option.some.inj hbv'⟩
        have hne1 : p.rel dir 2 ≠ p := rel_ne_self p dir 2 (by decide)
        have hne2 : p.rel dir 2 ≠ p.rel dir := pos_ne_of_ne p dir 2 1 (by decide)
        obtain ⟨hcr, hba⟩ := hpre.pre.kp (p.rel dir 2) hne1 hne2
        refine ⟨be, by rw [← hba]; exact hbe, ?_, ?_, ?_⟩
        · rw [← hbeq] at hdir; exact hdir
        · rw [← hbeq] at hext; exact hext
        · rw [← CR_isMoving hcr]; exact hmov
      have hact : ∀ j, t4.beMap (p.rel dir 2) = some j → t4.bes[j]!.removed = false →
          t4.bes[j]!.hasLevel = true ∧ t4.bes[j]!.progressO < 2 := by
        intro j hm hl
        have hne1 : p.rel dir 2 ≠ p := rel_ne_self p dir 2 (by decide)
        have hne2 : p.rel dir 2 ≠ p.rel dir := pos_ne_of_ne p dir 2 1 (by decide)
        obtain ⟨-, hba⟩ := hpre.pre.kp (p.rel dir 2) hne1 hne2
        exact act_of_beAt hgs hLow hLv (b := t4.bes[j]!) (by rw [hba]; exact beAt_of_live t4 _ j hm hl)
      exact tail_stickyK hS hC hst hpre r46 hact hF0 hFs4 hres hz hE

end UM.Speed.Ret


/-! ## (from P2KFinal) -/
/-
  UM.Speed.P2KFinal : `p2K3'_of` : the block-event accounting for the class-restricted density bound.
  Invariant Inv3' = Inv'' + LowOK (live BE: progressO ≤ 1) + HasLv (mapped live BE has its level).
-/

namespace UM.Speed
open UM

/-- LowOK plus: every mapped live block entity carries a level (true in every reachable state). -/
def LowOK' (s : St) : Prop := LowOK s ∧ Ret.HasLv s

def Inv3' (s : St) : Prop := Inv'' s ∧ LowOK' s

def LowEvent' : Prop := ∀ k st p b0 b1 (s : St), LowOK' s → ((triggerEvent k st p b0 b1).run s).2.oos = none →
  LowOK' ((triggerEvent k st p b0 b1).run s).2

def P2K3' : Prop :=
  ∀ n s, Inv3' s → s.handling = true → s.oos = none → (ph2 n s).oos = none → NZ s (ph2 n s) →
    ∃ M, MovesOK M ∧ ∀ k, k .piston = true → k .stickyPiston = true →
      AcctK k (sumK k M) M.length 0 s (ph2 n s)

theorem evFactK3_of (hE : ExtFactK) (hR : Ret.RetFactK3) : EvFactKI Inv3' := by
  intro k st p b0 b1 s hst hinv hh hoos hres hz
  cases k with
  | zero =>
    exfalso
    rw [triggerEvent_zero] at hres
    have := outOfFuel_oos (α := Bool) s
    rw [hres] at this; simp at this
  | succ n =>
    have hfr := frame_ev (n+1) st p b0 b1 s
    cases st with
    | noteBlock i kk pw =>
      rw [triggerEvent.eq_3]
      exact evK_nil (fun kk => acctK_refl kk s)
    | moving sticky f =>
      rw [triggerEvent.eq_4]
      have hq : Qs s ((discard (getBE p) >>= fun _ => pure false : M Bool).run s).2 :=
        Sq_getBE p s trivial
      rw [triggerEvent.eq_4] at hfr
      exact evK_nil (fun kk => acctK_of_qs kk hq)
    | piston sticky dir e =>
      rw [triggerEvent_piston] at hres hz hfr ⊢
      by_cases hsig : s.pistonSignal p dir = true
      · by_cases hb : b0 = 1 ∨ b0 = 2
        · -- recheck
          rw [run_pistonEv_recheck n sticky dir p b0 b1 s hsig hb] at hres hz hfr ⊢
          exact ⟨[], movesOK_nil, fun kk hk => ev_recheckK n sticky dir e p s hst hres hfr kk hk⟩
        · by_cases h0 : b0 = 0
          · subst h0
            exact hE n sticky dir e p b1 s hst hinv.1.toInv hh hoos hsig hres hz
          · have hb1 : b0 ≠ 1 := fun h => hb (Or.inl h)
            have hb2 : b0 ≠ 2 := fun h => hb (Or.inr h)
            rw [run_pistonEv_other n sticky dir p b0 b1 s h0 hb1 hb2]
            exact evK_nil (fun kk => acctK_refl kk s)
      · have hsig' : s.pistonSignal p dir = false := by simpa using hsig
        by_cases hb : b0 = 1 ∨ b0 = 2
        · exact hR n sticky dir e p b0 b1 s hst hinv.1.toInv hinv.2.1 hinv.2.2 hh hoos hsig' hb hres hz
        · by_cases h0 : b0 = 0
          · subst h0
            rw [run_pistonEv_nosig n sticky dir p b1 s hsig']
            exact evK_nil (fun kk => acctK_refl kk s)
          · have hb1 : b0 ≠ 1 := fun h => hb (Or.inl h)
            have hb2 : b0 ≠ 2 := fun h => hb (Or.inr h)
            rw [run_pistonEv_other n sticky dir p b0 b1 s h0 hb1 hb2]
            exact evK_nil (fun kk => acctK_refl kk s)
    | _ =>
      all_goals (
        rw [triggerEvent.eq_5 _ _ _ _ _ (by intro a b c h; cases h) (by intro a b c h; cases h) (by intro a b h; cases h)]
        exact evK_nil (fun kk => acctK_refl kk s))



theorem evFactK3 : EvFactKI Inv3' :=
  evFactK3_of (extFromK' qsSetBlock mbSplit mbCoreAVK')
    (Ret.retFromK' (fun n p dir sticky ext t h1 h2 => mbSplit' n p dir sticky ext t h1 h2) mbCoreAVK')

theorem p2K3'_of (hL : LowEvent') : P2K3' := by
  intro n s hi hh ho h2 hnz
  obtain ⟨M, hM, hA⟩ := p2SpecK_ofI Inv3'
    (fun s rest h => ⟨inv''_same h.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, h.2⟩) evFactK3
    (fun k st p b0 b1 s _ hi _ _ ho =>
      ⟨trigger_inv''_of mvEvent k st p b0 b1 s hi.1 ho, hL k st p b0 b1 s hi.2 ho⟩) n s hi hh ho h2 hnz
  exact ⟨M, hM, fun k h1 h2' => hA k ⟨h1, h2'⟩⟩

def HasLvEvent : Prop := ∀ k st p b0 b1 (s : St), Ret.HasLv s → ((triggerEvent k st p b0 b1).run s).2.oos = none →
  Ret.HasLv ((triggerEvent k st p b0 b1).run s).2

end UM.Speed

