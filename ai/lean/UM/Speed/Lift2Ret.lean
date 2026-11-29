/-
  UM.Speed.Lift2Ret : retraction events (and the recheck branch) keep a piston-free row R without sticky
  neighbours frozen; `ev_frozen` [P]: every block event does.
-/
import UM.Speed.Lift2Ext

namespace UM.Speed
open UM UM.Speed.X UM.Speed.Ret

theorem cr_real {x y : BS} (h : CR x y) (hy : realBS y = true) : realBS x = true := by
  rcases h with rfl | ⟨he, ht⟩ | ⟨-, rfl⟩
  · exact hy
  · clear he hy
    rcases ht with h | h | h | h <;> cases x <;> (try (rename_i sk _ _; cases sk)) <;> simp [BS.btype, realBS] at h ⊢
  · simp [realBS] at hy

/-- one cell that changed along CR with the same moving-block record reflects realness and block type. -/
theorem cell_refl {a b : St} {q : Pos} (hc : CR (a.world q) (b.world q)) (hb : a.beAt q = b.beAt q)
    (hr : b.view.real q = true) : a.view.real q = true ∧ (a.view.blk q).btype = (b.view.blk q).btype := by
  by_cases hm : (b.world q).isMoving = true
  · have hw : a.world q = b.world q := CR_moving hc hm
    obtain ⟨e1, e2⟩ := view_same a b q hw.symm hb.symm
    rw [← e1]; exact ⟨hr, by rw [e2]⟩
  · have hm' : (b.world q).isMoving = false := by simpa using hm
    have hma : (a.world q).isMoving = false := by rw [CR_isMoving hc]; exact hm'
    rw [real_st_nm b q hm'] at hr
    rw [real_st_nm a q hma, blk_st_nm a q hma, blk_st_nm b q hm']
    exact ⟨cr_real hc hr, cr_btype_real hc hr⟩

theorem fin_blkRefl {c : Pos} {a b : St} (h : Fin c a b) : BlkRefl a b := by
  intro q hq
  by_cases hqc : q = c
  · subst hqc; rw [view_air b q h.2.1] at hq; cases hq
  · exact cell_refl (h.1 q hqc).1 (h.1 q hqc).2 hq

theorem piston_btype (sk : Bool) (f g : Dir) (e e' : Bool) : (BS.piston sk f e).btype = (BS.piston sk g e').btype := by
  cases sk <;> rfl

/-- the retraction prefix reflects real cells and block types [P]. -/
theorem pre_blkRefl {sticky : Bool} {dir : Dir} {e : Bool} {p : Pos} {s t4 : St}
    (hst : s.world p = BS.piston sticky dir e) (hpre : PreK sticky dir p s t4) : BlkRefl s t4 := by
  intro q hq
  by_cases hqp : q = p
  · subst hqp
    obtain ⟨be, hbe, -, -, hbt⟩ := hpre.bpk
    have hms : (s.world q).isMoving = false := by rw [hst]; rfl
    refine ⟨by rw [real_st_nm s q hms, hst]; rfl, ?_⟩
    rw [blk_st_nm s q hms, hst, blk_st_mv t4 q sticky dir hpre.pre.wp be hbe, hbt]
    exact piston_btype _ _ _ _ _
  · rcases hpre.pre.rl q hqp with ⟨hc, hb⟩ | ⟨hw, -⟩
    · exact cell_refl hc hb hq
    · rw [view_air t4 q hw] at hq; cases hq

/-- PULL [P]: a moveBlocks pull from u (after the retraction prefix) keeps R frozen. -/
theorem pull_frozen (r0 : Pos) (d : Dir) (m : Nat) (dir : Dir) (p : Pos) (s u : St) (hgsu : GS u)
    (hpR : ¬ InRow r0 d p) (hns : NSR r0 d u) (hnp : NoPisR r0 d u)
    (hoos : ((moveBlocks (m+1) p dir true false).run u).2.oos = none)
    (hax : AxisStep d.axis s ((moveBlocks (m+1) p dir true false).run u).2) (hsz : s.bes.size ≤ u.bes.size) :
    Frz r0 d u ((moveBlocks (m+1) p dir true false).run u).2 := by
  have hLive : LiveMv u := fun q hq' => hgsu.gm q hq'
  have hBeOK : BeOK u := ⟨fun q id h => hgsu.sz q id h, fun q id h hr => hgsu.gp q _ (beAt_of_live u q id h hr)⟩
  rcases mbSplit' m p dir true false u hLive hBeOK with h | ⟨-, hq2⟩ | ⟨-, t1, r, hqs1, -, -, hb1, hres, hmc, hq2⟩
  · rw [hoos] at h; simp at h
  · exact frz_qs hq2 hns hnp
  · generalize hE : ((moveBlocks (m+1) p dir true false).run u).2 = E at *
    have haxD : r.toPush ≠ [] → dir.axis = d.axis := by
      intro hne
      obtain ⟨-, id, hge, be, hbe', hsrc, hdir⟩ := mbCore_fresh p dir true false r t1 hne
      have hEb : E.bes = ((mbCore p dir true false r).run t1).2.bes := hq2.1
      have hlt : id < E.bes.size := by rw [hEb]; exact (Array.getElem?_eq_some_iff.1 hbe').1
      have hget : E.bes[id] = be := by
        have := (Array.getElem?_eq_some_iff.1 hbe').2
        simp only [hEb]; exact this
      have hsz1 : t1.bes.size = u.bes.size := by rw [hqs1.1]
      have := hax id (by omega) hlt (by rw [hget]; exact hsrc)
      rw [hget, hdir] at this; exact this
    exact frz_trans (frz_qs hqs1 hns hnp) (fun ns1 np1 =>
      frz_trans (core_frozen r0 d p dir true false r t1 hb1 hres hmc haxD hpR ns1 np1)
        (fun ns2 np2 => frz_qs hq2 ns2 np2))

/-- tailR from u (Qx-above t4) [P]. -/
theorem tailR_frozen (r0 : Pos) (d : Dir) (n : Nat) (dir : Dir) (p : Pos) (b0 : Nat) (ms : BS) (s u : St)
    (hgsu : GS u) (hpR : ¬ InRow r0 d p) (hns : NSR r0 d u) (hnp : NoPisR r0 d u)
    (hoos : ((tailR n dir p b0 true ms).run u).2.oos = none)
    (hax : AxisStep d.axis s ((tailR n dir p b0 true ms).run u).2) (hsz : s.bes.size ≤ u.bes.size) :
    Frz r0 d u ((tailR n dir p b0 true ms).run u).2 := by
  by_cases hcnd : (b0 != 1 || ms.isAir || !u.isPushable ms (p.rel dir 2) dir.opp false dir
      || (ms.pushReaction != .pushPull && ms.btype != .piston && ms.btype != .stickyPiston)) = true
  · rw [tailR_run_set n dir p b0 true ms u hcnd] at hoos ⊢
    rcases sb_air n .removeBlock (p.rel dir) u hgsu with h | h
    · rw [hoos] at h; simp at h
    · exact frozen_of_refl (fin_blkRefl h) hns hnp
  · rw [tailR_run_move n dir p b0 true ms u hcnd] at hoos hax ⊢
    cases n with
    | zero =>
      have := moveBlocks_zero p dir true false u
      rw [hoos] at this; simp at this
    | succ m => exact pull_frozen r0 d m dir p s u hgsu hpR hns hnp hoos hax hsz

/-- RETRACTION EVENT [P]. -/
theorem ret_frozen (r0 : Pos) (d : Dir) (n : Nat) (sticky : Bool) (dir : Dir) (e : Bool) (p : Pos) (b0 b1 : Nat)
    (s : St) (hst : s.world p = .piston sticky dir e) (hinv : Inv3' s)
    (hsig : s.pistonSignal p dir = false) (hb : b0 = 1 ∨ b0 = 2)
    (hres : ((pistonEv n sticky dir p b0 b1).run s).2.oos = none)
    (hz : zeroTicks ((pistonEv n sticky dir p b0 b1).run s).2 = zeroTicks s)
    (hax : AxisStep d.axis s ((pistonEv n sticky dir p b0 b1).run s).2)
    (hns : NSR r0 d s) (hnp : NoPisR r0 d s) : Frz r0 d s ((pistonEv n sticky dir p b0 b1).run s).2 := by
  have hgs : GS s := GS_of_inv hinv.1.toInv
  have hLow : LowOK s := hinv.2.1
  have hLv : HasLv s := hinv.2.2
  have hpR := piston_not_row hst hnp
  obtain ⟨t1, h1⟩ : ∃ t1, t1 = ((retA n dir p).run s).2 := ⟨_, rfl⟩
  obtain ⟨t2, h2⟩ : ∃ t2, t2 = ((retP2a n sticky dir p).run t1).2 := ⟨_, rfl⟩
  obtain ⟨t3, h3⟩ : ∃ t3, t3 = ((retP2b sticky dir p b1).run t2).2 := ⟨_, rfl⟩
  obtain ⟨t4, h4⟩ : ∃ t4, t4 = ((retP3 n sticky dir p).run t3).2 := ⟨_, rfl⟩
  obtain ⟨tEnd, hT⟩ : ∃ tEnd, tEnd = ((retTail n sticky dir p b0).run t4).2 := ⟨_, rfl⟩
  have hEnd : ((pistonEv n sticky dir p b0 b1).run s).2 = tEnd := by
    rw [run_pistonEv_ret n sticky dir p b0 b1 s hsig hb, retBody_run, retRest_eq, hT, h4, h3, h2, h1]
    rfl
  rw [hEnd] at hres hz hax ⊢
  have F2 : Frame t1 t2 := by rw [h2]; exact frame_retP2a n sticky dir p t1
  have F3 : Frame t2 t3 := by rw [h3]; exact frame_retP2b sticky dir p b1 t2
  have F4 : Frame t3 t4 := by rw [h4]; exact frame_retP3 n sticky dir p t3
  have F5 : Frame t4 tEnd := by rw [hT]; exact frame_retTail n sticky dir p b0 t4
  have F1 : Frame s t1 := by rw [h1]; exact frame_retA n dir p s
  have noBad : ∀ t', Frame t' tEnd → (t'.oos.isSome = true ∨ zeroTicks s < zeroTicks t') → False := by
    intro t' hF hbad
    rcases hbad with hbad | hbad
    · have := hF.2.2 hbad; rw [hres] at this; simp at this
    · have := zeroTicks_mono hF.1; omega
  rcases prefix_specK' n sticky dir e p b1 s hgs hLow hLv hst t1 t2 t3 t4 h1 h2 h3 h4 with hb1 | hb2 | hpre
  · exact (noBad t1 (frame_trans F2 (frame_trans F3 (frame_trans F4 F5))) hb1).elim
  · exact (noBad t2 (frame_trans F3 (frame_trans F4 F5)) (Or.inl hb2)).elim
  · have P4 : Frz r0 d s t4 := frozen_of_refl (pre_blkRefl hst hpre) hns hnp
    have hsz : s.bes.size ≤ t4.bes.size := by
      have := (rb_retPrefix n sticky dir p b1 s).1
      rw [h4, h3, h2, h1]; exact this
    cases sticky
    · -- non-sticky: the arm becomes air
      rw [retTail_false] at hT
      have hE' : tEnd = ((setBlock n .removeBlock (p.rel dir) .air 3 512).run t4).2 := hT
      rcases sb_air n .removeBlock (p.rel dir) t4 hpre.pre.gs with h | h
      · exfalso; rw [← hE', hres] at h; simp at h
      · rw [← hE'] at h
        exact frz_trans P4 (fun ns np => frozen_of_refl (fin_blkRefl h) ns np)
    · have hE : tEnd = ((tailS n dir p b0).run t4).2 := by rw [hT, retTail_true]
      have htwo : p.rel dir 2 ≠ p := rel_ne_self p dir 2 (by decide)
      rw [tailS_eq] at hE
      refine frz_trans P4 (fun ns4 np4 => ?_)
      by_cases hmv : (t4.world (p.rel dir 2)).isMoving = true
      · obtain ⟨a, f, hms⟩ : ∃ a f, t4.world (p.rel dir 2) = .moving a f := by
          cases h : t4.world (p.rel dir 2) <;> simp_all [BS.isMoving]
        rw [hms] at hE
        obtain ⟨o, t', hg⟩ : ∃ o t', (getBE (p.rel dir 2)).run t4 = (o, t') := ⟨_, _, rfl⟩
        cases o with
        | none =>
          have h1' : ((getBE (p.rel dir 2)).run t4).1 = none := by rw [hg]
          rw [tailM_none n dir p b0 a f t4 h1', hg] at hE
          have hq : X.Qx t4 t' := by
            have := X.Sq_getBE (p.rel dir 2) t4 trivial; rw [hg] at this; exact this
          have hgs' : GS t' := (Qy.of_Qx (p.rel dir) hq).gs hpre.pre.gs
          have F' := frz_qs hq.1 ns4 np4
          rw [hE] at hres hax ⊢
          exact frz_trans F' (fun ns np => tailR_frozen r0 d n dir p b0 _ s t' hgs' hpR ns np hres hax
            (by rw [hq.1.1]; exact hsz))
        | some j =>
          have h1' : ((getBE (p.rel dir 2)).run t4).1 = some j := by rw [hg]
          obtain ⟨hm, hl, ht'⟩ := getBE_run_some (p.rel dir 2) t4 j h1'
          rw [tailM_some n dir p b0 a f t4 j h1' t4 ht'] at hE
          by_cases hce : (t4.bes[j]!.dir == dir && t4.bes[j]!.extending) = true
          · rw [if_pos hce] at hE
            cases n with
            | zero =>
              exfalso
              have : ((beFinalTick 0 j).run t4).2.oos.isSome = true := by
                rw [beFinalTick.eq_1]; exact outOfFuel_oos (α := Unit) t4
              rw [← hE, hres] at this; simp at this
            | succ k =>
              have hne1 : p.rel dir 2 ≠ p := htwo
              have hne2 : p.rel dir 2 ≠ p.rel dir := pos_ne_of_ne p dir 2 1 (by decide)
              obtain ⟨-, hba⟩ := hpre.pre.kp (p.rel dir 2) hne1 hne2
              have hact := act_of_beAt hgs hLow hLv (b := t4.bes[j]!) (by rw [hba]; exact beAt_of_live t4 _ j hm hl)
              have hFs4 : Frame s t4 := frame_trans F1 (frame_trans F2 (frame_trans F3 F4))
              rcases ft_specK k t4 j (p.rel dir 2) hpre.pre.gs hm hl hact with h | h | ⟨h, -⟩
              · exfalso; rw [← hE, hres] at h; simp at h
              · exfalso
                have := zeroTicks_mono hFs4.1
                rw [← hE] at h; omega
              · rw [← hE] at h
                exact frozen_of_refl (fin_blkRefl h) ns4 np4
          · rw [if_neg hce] at hE
            rw [hE] at hres hax ⊢
            exact tailR_frozen r0 d n dir p b0 _ s t4 hpre.pre.gs hpR ns4 np4 hres hax hsz
      · have hnm : (t4.world (p.rel dir 2)).isMoving = false := by simpa using hmv
        rw [tailM_nm n dir p b0 _ hnm] at hE
        rw [hE] at hres hax ⊢
        exact tailR_frozen r0 d n dir p b0 _ s t4 hpre.pre.gs hpR ns4 np4 hres hax hsz

end UM.Speed
#print axioms UM.Speed.ret_frozen
