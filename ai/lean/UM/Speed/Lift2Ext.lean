/-
  UM.Speed.Lift2Ext : the push / pull shadow `mbCore` keeps a piston-free row R without sticky neighbours frozen
  (`core_frozen` [P]), the building block of `FrozenPh2` for extension and retraction events.
-/
import UM.Speed.Lift2

namespace UM.Speed
open UM

/-! ## row geometry -/

theorem axis_cases {e d : Dir} (h : e.axis = d.axis) : e = d ∨ e = d.opp := by
  cases e <;> cases d <;> simp_all [Dir.axis, Dir.opp]

theorem inRow_rel {r0 : Pos} {d e : Dir} {q : Pos} (h : InRow r0 d q) (he : e.axis = d.axis) (k : Int) :
    InRow r0 d (q.rel e k) := by
  obtain ⟨j, rfl⟩ := h
  rcases axis_cases he with rfl | rfl
  · exact ⟨j + k, rel_add _ _ _ _⟩
  · exact ⟨j + -k, by rw [rel_opp_neg, rel_add]⟩

theorem inRow_back {r0 : Pos} {d e : Dir} {q : Pos} {k : Int} (h : InRow r0 d (q.rel e k)) (he : e.axis = d.axis) :
    InRow r0 d q := by
  have := inRow_rel h he (-k)
  rwa [rel_add, show k + -k = 0 by omega, show q.rel e 0 = q by simp [Pos.rel]] at this

theorem rel_comm (y : Pos) (e e' : Dir) (k k' : Int) : (y.rel e k).rel e' k' = (y.rel e' k').rel e k := by
  rcases h1 : e.step with ⟨a1, b1, c1⟩
  rcases h2 : e'.step with ⟨a2, b2, c2⟩
  simp only [Pos.rel, h1, h2, Pos.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem adjRow_rel {r0 : Pos} {d e : Dir} {y : Pos} (h : AdjRow r0 d (y.rel e k)) (he : e.axis = d.axis) :
    AdjRow r0 d y := by
  obtain ⟨e', he', hr⟩ := h
  refine ⟨e', he', ?_⟩
  have : (y.rel e k).rel e' = (y.rel e').rel e k := rel_comm y e e' k 1
  rw [this] at hr
  exact inRow_back hr he

theorem pd_axis' (dir : Dir) (e : Bool) : (if e then dir else dir.opp).axis = dir.axis := by
  cases e <;> cases dir <;> rfl

/-! ## views at a cell -/

theorem view_mv_some (s : St) (q : Pos) (a : Bool) (f : Dir) (be : BE) (hw : s.world q = .moving a f)
    (hb : s.beAt q = some be) : s.view.real q = realBS be.moved ∧ s.view.blk q = be.moved := by
  refine ⟨?_, blk_st_mv s q a f hw be hb⟩
  simp [View.real, St.view, hw, hb, BE.v]

theorem view_air (s : St) (q : Pos) (hw : s.world q = .air) : s.view.real q = false := by
  simp [View.real, St.view, hw, realBS]

theorem view_same (a b : St) (q : Pos) (hw : b.world q = a.world q) (hb : b.beAt q = a.beAt q) :
    b.view.real q = a.view.real q ∧ b.view.blk q = a.view.blk q := by
  simp [View.real, View.blk, St.view, hw, hb]

theorem real_sticky_world {t : St} {y : Pos} (h : (t.world y).isSticky = true) :
    t.view.real y = true ∧ (t.view.blk y).isSticky = true := by
  have hm : (t.world y).isMoving = false := by cases hw : t.world y <;> simp_all [BS.isSticky, BS.isMoving]
  rw [real_st_nm t y hm, blk_st_nm t y hm]
  refine ⟨?_, h⟩
  cases hw : t.world y <;> simp_all [BS.isSticky, realBS]

/-! ## the core lemma -/

/-- a pushed / pulled cell is never in R: it is on the pusher's row (and the pusher is not in R) or next to a
    sticky block of a neighbouring row of R (excluded by NSR). -/
theorem pushed_not_row (r0 : Pos) (d : Dir) (p : Pos) (dir : Dir) (ext : Bool) (r : RSt) (t : St)
    (hres : resolve t p dir ext = some (true, r)) (hax : dir.axis = d.axis) (hpR : ¬ InRow r0 d p)
    (hns : NSR r0 d t) (x : Pos) (hx : x ∈ r.toPush) : ¬ InRow r0 d x := by
  intro hxR
  have hpd : (RCtx.mk' p dir ext).pushDir.axis = d.axis := by
    show (if ext then dir else dir.opp).axis = d.axis; rw [pd_axis']; exact hax
  rcases entry_resolve t p dir ext true r hres x hx with ⟨k, hk⟩ | ⟨y, hy, e, he, k, hk⟩
  · rw [hk] at hxR
    have hst := inRow_back hxR hpd
    apply hpR
    cases ext
    · exact inRow_back (e := dir) (k := 2) hst hax
    · exact inRow_back (e := dir) (k := 1) hst hax
  · rw [hk] at hxR
    have hyr := inRow_back hxR hpd
    have hadj : AdjRow r0 d y := ⟨e, by rw [← hpd]; exact he, hyr⟩
    obtain ⟨hr, hs⟩ := real_sticky_world hy
    exact hns y hr hs hadj

theorem newB_moved (d : Pos) (a : Bool) (f : Dir) (m : BS) (dir : Dir) (ext src : Bool) :
    (newB d a f m dir ext src).moved = m := rfl

/-- CORE [P]: the shadow of a successful push / pull adds no real cell to R and keeps NSR and NoPisR, when the
    move is along the travel axis (or empty) and the pusher is not in R. -/
theorem core_frozen (r0 : Pos) (d : Dir) (p : Pos) (dir : Dir) (sticky ext : Bool) (r : RSt) (t : St)
    (hok : BeOK t) (hres : resolve t p dir ext = some (true, r))
    (hmc : ((mbCore p dir sticky ext r).run t).1 = true)
    (hax : r.toPush ≠ [] → dir.axis = d.axis) (hpR : ¬ InRow r0 d p) (hns : NSR r0 d t) (hnp : NoPisR r0 d t) :
    NSR r0 d ((mbCore p dir sticky ext r).run t).2 ∧ NoPisR r0 d ((mbCore p dir sticky ext r).run t).2 ∧
      ∀ q, InRow r0 d q → ((mbCore p dir sticky ext r).run t).2.view.real q = true → t.view.real q = true := by
  obtain ⟨-, hnd, -, hpush, -, -⟩ := resolve_facts t p dir ext r hres
  have hpT : p ∉ r.toPush := fun h => (hpush p h).2 rfl
  obtain ⟨-, hwD, hbD, hwV, hwA, hbA, hwO, hbO⟩ :=
    mbCore_spec p dir sticky ext r t hok hnd hpT _ rfl hmc
  generalize hI : ((mbCore p dir sticky ext r).run t).2 = I at *
  let pd := if ext then dir else dir.opp
  -- classification of a cell of I
  have key : ∀ y, I.view.real y = true →
      (∃ x ∈ r.toPush, x.rel pd = y ∧ I.view.blk y = t.world x ∧ realBS (t.world x) = true) ∨
      (I.view.real y = t.view.real y ∧ I.view.blk y = t.view.blk y) := by
    intro y hy
    by_cases hd : ∃ x ∈ r.toPush, x.rel pd = y
    · obtain ⟨x, hx, rfl⟩ := hd
      obtain ⟨hr, hb⟩ := view_mv_some I _ false dir _ (hwD x hx) (hbD x hx)
      rw [newB_moved] at hr hb
      exact Or.inl ⟨x, hx, rfl, hb, by rw [← hr]; exact hy⟩
    · have hd' : ∀ x ∈ r.toPush, x.rel pd ≠ y := fun x hx e => hd ⟨x, hx, e⟩
      by_cases ha : ext = true ∧ y = p.rel dir
      · obtain ⟨he, rfl⟩ := ha
        obtain ⟨hr, -⟩ := view_mv_some I _ sticky dir _ (hwA he) (hbA he)
        rw [newB_moved] at hr; rw [hr] at hy; simp [realBS] at hy
      · have ha' : ext = true → y ≠ p.rel dir := fun he e => ha ⟨he, e⟩
        by_cases hT : y ∈ r.toPush
        · rw [view_air I y (hwV y hT hd' ha')] at hy; cases hy
        · exact Or.inr (view_same t I y (hwO y hT hd' ha') (hbO y hd' ha'))
  refine ⟨fun y hy hst hadj => ?_, fun q hq hr => ?_, fun q hq hr => ?_⟩
  · rcases key y hy with ⟨x, hx, rfl, hb, hrx⟩ | ⟨e1, e2⟩
    · have hax' : dir.axis = d.axis := hax (List.ne_nil_of_mem hx)
      have hm : (t.world x).isMoving = false := by
        have := (hpush x hx).1; simp only [St.get] at this; cases hw : t.world x <;> simp_all [Pushed, BS.isMoving]
      have hreal : t.view.real x = true := by rw [real_st_nm t x hm]; exact hrx
      have hblk : (t.view.blk x).isSticky = true := by rw [blk_st_nm t x hm, ← hb]; exact hst
      exact hns x hreal hblk (adjRow_rel (e := pd) hadj (by rw [pd_axis']; exact hax'))
    · rw [e1] at hy; rw [e2] at hst; exact hns y hy hst hadj
  · rcases key q hr with ⟨x, hx, rfl, -, -⟩ | ⟨e1, e2⟩
    · have hax' : dir.axis = d.axis := hax (List.ne_nil_of_mem hx)
      exact absurd (inRow_back (e := pd) hq (by rw [pd_axis']; exact hax'))
        (pushed_not_row r0 d p dir ext r t hres hax' hpR hns x hx)
    · rw [e1] at hr; rw [e2]; exact hnp q hq hr
  · rcases key q hr with ⟨x, hx, rfl, -, -⟩ | ⟨e1, -⟩
    · have hax' : dir.axis = d.axis := hax (List.ne_nil_of_mem hx)
      exact absurd (inRow_back (e := pd) hq (by rw [pd_axis']; exact hax'))
        (pushed_not_row r0 d p dir ext r t hres hax' hpR hns x hx)
    · rw [← e1]; exact hr

/-! ## steps -/

def Frz (r0 : Pos) (d : Dir) (a b : St) : Prop :=
  NSR r0 d b ∧ NoPisR r0 d b ∧ ∀ q, InRow r0 d q → b.view.real q = true → a.view.real q = true

theorem frz_trans {r0 : Pos} {d : Dir} {a b c : St} (h : Frz r0 d a b) (k : NSR r0 d b → NoPisR r0 d b → Frz r0 d b c) :
    Frz r0 d a c := by
  obtain ⟨k1, k2, k3⟩ := k h.1 h.2.1
  exact ⟨k1, k2, fun q hq hr => h.2.2 q hq (k3 q hq hr)⟩

theorem frz_qs {r0 : Pos} {d : Dir} {a b : St} (h : Qs a b) (hns : NSR r0 d a) (hnp : NoPisR r0 d a) : Frz r0 d a b :=
  frozen_of_refl (qs_blkRefl h) hns hnp

theorem frz_view {r0 : Pos} {d : Dir} {a b : St} (h : b.view = a.view) (hns : NSR r0 d a) (hnp : NoPisR r0 d a) :
    Frz r0 d a b := frozen_of_refl (blkRefl_view h) hns hnp

theorem frz_wr {r0 : Pos} {d : Dir} (I : St) (p : Pos) (st : BS) (hs : st.isSticky = false) (hm : st.isMoving = false)
    (hpR : ¬ InRow r0 d p) (hns : NSR r0 d I) (hnp : NoPisR r0 d I) : Frz r0 d I (wr I p st) := by
  have same : ∀ q, q ≠ p → (wr I p st).view.real q = I.view.real q ∧ (wr I p st).view.blk q = I.view.blk q :=
    fun q hq => view_same I (wr I p st) q (by simp [wr, updFun, hq]) rfl
  have wp : (wr I p st).world p = st := by simp [wr, updFun]
  refine ⟨fun y hy hst hadj => ?_, fun q hq hr => ?_, fun q hq hr => ?_⟩
  · by_cases hyp : y = p
    · subst hyp
      rw [blk_st_nm _ y (by rw [wp]; exact hm), wp, hs] at hst; cases hst
    · obtain ⟨e1, e2⟩ := same y hyp
      rw [e1] at hy; rw [e2] at hst; exact hns y hy hst hadj
  · have hqp : q ≠ p := fun e => hpR (e ▸ hq)
    obtain ⟨e1, e2⟩ := same q hqp
    rw [e1] at hr; rw [e2]; exact hnp q hq hr
  · have hqp : q ≠ p := fun e => hpR (e ▸ hq)
    rw [← (same q hqp).1]; exact hr

theorem piston_not_row {r0 : Pos} {d : Dir} {s : St} {p : Pos} {sk : Bool} {f : Dir} {e : Bool}
    (hst : s.world p = .piston sk f e) (hnp : NoPisR r0 d s) : ¬ InRow r0 d p := by
  intro hp
  have hm : (s.world p).isMoving = false := by rw [hst]; rfl
  have hr : s.view.real p = true := by rw [real_st_nm s p hm, hst]; rfl
  have := hnp p hp hr
  rw [blk_st_nm s p hm, hst] at this
  cases sk <;> simp [pistonT, BS.btype] at this

/-- EXTENSION EVENT [P]. -/
theorem ext_frozen (r0 : Pos) (d : Dir) (n : Nat) (sticky : Bool) (dir : Dir) (e : Bool) (p : Pos) (b1 : Nat) (s : St)
    (hst : s.world p = .piston sticky dir e) (hinv : Inv s) (hsig : s.pistonSignal p dir = true)
    (hres : ((pistonEv n sticky dir p 0 b1).run s).2.oos = none)
    (hax : AxisStep d.axis s ((pistonEv n sticky dir p 0 b1).run s).2)
    (hns : NSR r0 d s) (hnp : NoPisR r0 d s) : Frz r0 d s ((pistonEv n sticky dir p 0 b1).run s).2 := by
  have hLs : LiveMv s := liveMv_of_inv hinv
  have hBe : BeOK s := ⟨hinv.mapSize, fun p id h hr => (hinv.mapLive p id h hr).1⟩
  have hpa : s.world p ≠ .air := by rw [hst]; intro h; cases h
  have hpR := piston_not_row hst hnp
  rw [run_pistonEv_ext n sticky dir p b1 s hsig] at hres hax ⊢
  have hFin : Frame ((moveBlocks n p dir sticky true).run s).2
      (if ((moveBlocks n p dir sticky true).run s).1 = true then
        ((setBlock n .pistonExtended p (BS.piston sticky dir true) 67 512 >>= fun _ => pure true : M Bool).run
          ((moveBlocks n p dir sticky true).run s).2)
       else (false, ((moveBlocks n p dir sticky true).run s).2)).2 := by
    split
    · exact frame_sb n _ _ _ _ _ _
    · exact frame_refl _
  have hoosM : ((moveBlocks n p dir sticky true).run s).2.oos = none := oos_back hFin hres
  cases n with
  | zero =>
    exfalso
    have h0 : moveBlocks 0 p dir sticky true = outOfFuel := by rw [moveBlocks.eq_1]
    have h2 := outOfFuel_oos (α := Bool) s
    rw [← h0] at h2
    rw [hoosM] at h2; simp at h2
  | succ m =>
    rcases mbSplit m p dir sticky true s hLs with h | ⟨hb, hq⟩ | ⟨hb, t1, r, hq1, hext, hl1, hres1, hmc, hq2⟩
    · rw [hoosM] at h; simp at h
    · rw [if_neg (by simp [hb])]
      rw [if_neg (by simp [hb])] at hax
      exact frz_qs hq hns hnp
    · rw [if_pos hb] at hres hax ⊢
      have ht1 : t1 = s := hext rfl
      rw [ht1] at hres1 hmc hq2
      have hdef : ∀ x : St, ((setBlock (m+1) .pistonExtended p (BS.piston sticky dir true) 67 512 >>= fun _ => pure true : M Bool).run x).2 =
          ((setBlock (m+1) .pistonExtended p (BS.piston sticky dir true) 67 512).run x).2 := fun _ => rfl
      rw [hdef] at hres hax ⊢
      obtain ⟨-, hLI, -, hIw, -, -, -⟩ := mbCoreAV' p dir sticky true r s hLs hBe hpa hres1 hmc
      generalize hI : ((mbCore p dir sticky true r).run s).2 = I at *
      generalize hMs : ((moveBlocks (m+1) p dir sticky true).run s).2 = Ms at *
      have hbe : (Ms.world p).hasBE = false := by
        cases hne' : (Ms.world p).hasBE
        · rfl
        · exfalso
          have := CR_hasBE' (hq2.2.2 p) hne'
          rw [hIw, hst] at this
          rw [← this] at hne'
          simp [BS.hasBE] at hne'
      have hvac : (BS.piston sticky dir true).hasBE = true → Ms.beAt p = none := by
        intro h; simp [BS.hasBE] at h
      rcases qsSetBlock m .pistonExtended p (BS.piston sticky dir true) 67 512 I Ms hq2 hLI hbe hvac with h | hq3
      · rw [hres] at h; simp at h
      · generalize hF : ((setBlock (m+1) .pistonExtended p (BS.piston sticky dir true) 67 512).run Ms).2 = F at *
        -- the move is along the travel axis when it moves something
        have haxD : r.toPush ≠ [] → dir.axis = d.axis := by
          intro hne
          obtain ⟨-, id, hge, be, hbe', hsrc, hdir⟩ := mbCore_fresh p dir sticky true r s hne
          rw [hI] at hbe'
          have hFb : F.bes = I.bes := by rw [hq3.1]; rfl
          have hlt : id < F.bes.size := by rw [hFb]; exact (Array.getElem?_eq_some_iff.1 hbe').1
          have hget : F.bes[id] = be := by
            have := (Array.getElem?_eq_some_iff.1 hbe').2
            simp only [hFb]; exact this
          have := hax id hge hlt (by rw [hget]; exact hsrc)
          rw [hget, hdir] at this; exact this
        have c1 := core_frozen r0 d p dir sticky true r s hBe hres1 hmc haxD hpR hns hnp
        rw [hI] at c1
        refine frz_trans c1 (fun ns1 np1 => frz_trans (frz_wr I p _ (by rfl) (by rfl) hpR ns1 np1)
          (fun ns2 np2 => frz_qs hq3 ns2 np2))


end UM.Speed
#print axioms UM.Speed.core_frozen
#print axioms UM.Speed.ext_frozen
