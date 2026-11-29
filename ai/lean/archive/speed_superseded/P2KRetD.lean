/-
  UM.Speed.P2KRetD : the retraction assembly for the class accounting (K versions of P2RetFinal's
  av_of_rl / exit_ok / pull_goal / tailR_goal / tail_sticky / tail_nonsticky).
-/
import UM.Speed.P2KRetC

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
