/-
  UM.Speed.P2RRet : the retraction event with the rear-sum accounting (copy of the P2KRet chain, leaves changed).
-/
import UM.Speed.P2REv

namespace UM.Speed.Ret
open UM UM.Speed

/-- the goal of one retraction event, with the rear-sum conjunct (axis premise on the piston direction). -/
def RetGoalR (d dd : Dir) (s E : St) : Prop :=
  ∃ M, MovesOK M ∧ (∀ kk : BType → Bool, PK kk → AcctK kk (sumK kk M) M.length 0 s E) ∧
    ∀ L, Cov L s E → cnt L E.view = cnt L s.view →
      (Fresh s dd E → dd.axis = d.axis) →
      rearSum L E.view d ≤ rearSum L s.view d + (ones M : Int)


theorem axis_opp' (d : Dir) : d.opp.axis = d.axis := by cases d <;> rfl

theorem real_ne_air {V : View} {q : Pos} (h : V.real q = true) : V.world q ≠ .air := fun ha => by
  rw [real_air ha] at h; cases h

theorem cr_noslime {x y : BS} (h : CR x y) (h1 : x ≠ .slime) (h2 : x ≠ .honey) : y ≠ .slime ∧ y ≠ .honey := by
  rcases h with rfl | ⟨e, c⟩ | ⟨r, rfl⟩
  · exact ⟨h1, h2⟩
  · constructor
    · intro hy; rw [hy] at e; have e' : x.btype = BType.slime := e; rw [e'] at c; simp at c
    · intro hy; rw [hy] at e; have e' : x.btype = BType.honey := e; rw [e'] at c; simp at c
  · exact ⟨by simp, by simp⟩

theorem slimeFree_qs {a b : St} (h : Qs a b) (ha : SlimeFree a) : SlimeFree b :=
  fun q => cr_noslime (h.2.2 q) (ha q).1 (ha q).2

theorem slimeFree_rv {p : Pos} {a b : St} (h : Rv p a b) (ha : SlimeFree a) (hp : b.world p ≠ .slime ∧ b.world p ≠ .honey) :
    SlimeFree b := by
  intro q
  by_cases hq : q = p
  · subst hq; exact hp
  · rcases h q hq with ⟨hc, -⟩ | ⟨hw, -, -⟩
    · exact cr_noslime hc (ha q).1 (ha q).2
    · rw [hw]; exact ⟨by simp, by simp⟩

theorem real_sub_rv {p : Pos} {a b : St} (h : Rv p a b) (hp : b.view.real p = true → a.view.real p = true) :
    ∀ q, b.view.real q = true → a.view.real q = true := by
  intro q hq
  by_cases hqp : q = p
  · subst hqp; exact hp hq
  · rcases h q hqp with ⟨hc, he⟩ | ⟨hw, hn, -⟩
    · exact cr_real (Va := a.view) (Vb := b.view) hc (by simp [St.view, he]) hq
    · rw [real_air hw] at hq; cases hq

theorem exit_okKR (d : Dir) {sticky : Bool} {dir : Dir} {e : Bool} {p : Pos} {s t E : St}
    (hst : s.world p = BS.piston sticky dir e) (hF : Frame s E) (hpre : PreK sticky dir p s t)
    (hk : KeepK p t E) : RetGoalR d dir s E := by
  have hwp : E.world p = .moving sticky dir := by rw [hk.2.1]; exact hpre.pre.wp
  have hbp : ∃ be, E.beAt p = some be ∧ be.progress = 0 ∧ realBS be.moved = true ∧
      be.moved.btype = (BS.piston sticky dir false).btype := by
    obtain ⟨be, h1, h2, h3, h4⟩ := hpre.bpk
    exact ⟨be, by rw [hk.2.2]; exact h1, h2, h3, h4⟩
  refine ⟨[], movesOK_nil, fun kk hk' => ?_, ?_⟩
  · show AcctK kk 0 0 0 s E
    refine (AcqK_iff kk 0 0 s E).2 ?_
    exact (AcqK_of_AVK hF (av_of_rvK kk hk' hst (Rv.trans hpre.rv hk.1) hwp hbp)).mono (by omega)
  · intro L _ hcnt _
    have hsub := real_sub_rv (Rv.trans hpre.rv hk.1)
      (fun _ => pw_real_piston sticky dir e s.view p (by simpa [St.view] using hst))
    have := (Rear.loss_quiet hsub hcnt d).2.1
    simp only [ones, List.filter_nil, List.length_nil]
    omega

/-- [E2'] (same statement as `MbSplit'` of `P2Erase`): `MbSplit` with `BeOK` carried along. -/
theorem pull_goalKR (d : Dir) (hS : MbSplitB) (hC : MbCoreAVK') {n : Nat} {dir : Dir} {e : Bool} {p : Pos}
    {s t4 u tEnd : St} (hst : s.world p = BS.piston true dir e) (hsf : SlimeFree s) (hpre : PreK true dir p s t4)
    (hq : X.Qx t4 u) (hw0 : s.view.w p = 0) (hFs : Frame s tEnd) (hoosE : tEnd.oos = none)
    (hE : tEnd = ((moveBlocks n p dir true false).run u).2) (hsz : s.bes.size ≤ t4.bes.size) : RetGoalR d dir s tEnd := by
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
    · exact exit_okKR d hst hFs hpre (KeepK.trans hkeep (by rw [hE]; exact KeepK.of_qs hq2 hum))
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
      obtain ⟨hd0, hnd, hlen, hP, hstart, hcl⟩ := resolve_facts t1' p dir false r hres
      refine ⟨if r.toPush = [] then [] else [r.toPush.map t1'.get], movesOK_rec _ _ hlen, fun kk hkk => ?_, ?_⟩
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
      -- the rear sums
      have hpT : p ∉ r.toPush := fun h => (hP p h).2 rfl
      have hsfu : SlimeFree u := slimeFree_rv hrlu hsf (by rw [hup]; exact ⟨by simp, by simp⟩)
      have hsf1 : SlimeFree t1' := slimeFree_qs hqs1 hsfu
      have hrs : ∀ q, u.view.real q = true → s.view.real q = true :=
        real_sub_rv hrlu (fun _ => pw_real_piston true dir e s.view p (by simpa [St.view] using hst))
      have hr1 : ∀ q, t1'.view.real q = true → u.view.real q = true := fun q h => hqs1.real h
      generalize ht' : ((mbCore p dir true false r).run t1').2 = t' at hAV0 hcov hq2
      have hmcs := mbCore_spec p dir true false r t1' hb1 hnd hpT t' ht' hmc
      have hrE : ∀ q, tEnd.view.real q = true → t'.view.real q = true := fun q h => hq2.real (by rw [← hE]; exact h)
      intro L hCv hcnt hax
      have hnair_s : ∀ q, t1'.world q ≠ .air → q ∈ L := fun q h => hCv.2.1 q (hnair_u q (hnair_t1 q h))
      have hsuppT : ∀ q, t'.world q ≠ .air → q ∈ L := by
        intro q h
        rcases hcov q h with h' | h'
        · exact hnair_s q h'
        · apply cov_end hCv _ hFs
          have := X.CR_from_moving (hq2.2.2 q) h'
          show tEnd.world q ≠ BS.air
          rw [hE, this]
          intro hh; rw [hh] at h'; cases h'
      have hcnt1 : cnt L t'.view ≤ cnt L t1'.view := by
        have := (hAV0 allT rfl rfl ⟨0, 0, 0⟩ L ⟨by decide, by decide, by decide⟩ hCv.1 (fun q h => hnair_s q h) hsuppT).1
        rwa [cntK_all, cntK_all] at this
      have hcu : cnt L t1'.view ≤ cnt L u.view := cnt_mono hr1
      have hcs : cnt L u.view ≤ cnt L s.view := cnt_mono hrs
      have hcE : cnt L tEnd.view ≤ cnt L t'.view := cnt_mono hrE
      have qE := Rear.real_eq_of_cnt hrE (by omega : cnt L tEnd.view = cnt L t'.view)
      have q1 := Rear.real_eq_of_cnt hr1 (by omega : cnt L t1'.view = cnt L u.view)
      have q2 := Rear.real_eq_of_cnt hrs (by omega : cnt L u.view = cnt L s.view)
      have rE : rearSum L tEnd.view d = rearSum L t'.view d := (Rear.rear_congr L t'.view tEnd.view d qE).1.symm
      have r12 : rearSum L s.view d = rearSum L t1'.view d := by
        have a1 := (Rear.rear_congr L s.view u.view d q2).1
        have a2 := (Rear.rear_congr L u.view t1'.view d q1).1
        omega
      rw [rE, r12]
      obtain ⟨-, hWd, hBd, hWv, -, -, hWo, hBo⟩ := hmcs
      simp only [Bool.false_eq_true, ↓reduceIte] at hWd hBd hWv hWo hBo
      by_cases hT0 : r.toPush = []
      · have hsame : ∀ q, t'.view.real q = t1'.view.real q := by
          intro q
          have e1 := hWo q (by rw [hT0]; simp) (by intro x hx; rw [hT0] at hx; simp at hx) (fun h => by cases h)
          have e2 := hBo q (by intro x hx; rw [hT0] at hx; simp at hx) (fun h => by cases h)
          unfold View.real
          simp only [St.view, e1, e2]
        have := (Rear.rear_congr L t'.view t1'.view d (fun q _ => hsame q)).1
        simp only [hT0, ones, ite_true, List.filter_nil, List.length_nil]
        omega
      · -- the pulled block
        have hx2 : p.rel dir 2 ∈ r.toPush := by simpa using hstart hT0
        have hne : (p.rel dir 2).rel dir.opp = p.rel dir := by
          cases dir <;> simp [Pos.rel, Dir.step, Dir.opp] <;> omega
        have hair : t1'.world (p.rel dir) = .air := by
          have h1 := hcl _ hx2
          simp only [Bool.false_eq_true, ↓reduceIte] at h1
          rw [hne] at h1
          rcases h1 with h1 | h1
          · exfalso
            have h2 := hcl _ h1
            simp only [Bool.false_eq_true, ↓reduceIte] at h2
            have hp0 : (p.rel dir).rel dir.opp = p := by
              cases p; cases dir <;> simp [Pos.rel, Dir.step, Dir.opp] <;> omega
            rw [hp0] at h2
            rcases h2 with h2 | h2
            · exact (hP p h2).2 rfl
            · have : t1'.world p = .air := by simpa [St.get] using h2
              rw [hp1] at this; cases this
          · simpa [St.get] using h1
        have hairB : (t1'.world (p.rel dir)).isAir = true := by rw [hair]; rfl
        have hx1 : r.toPush = [p.rel dir 2] := by
          rcases pullOne t1' p dir r hsf1 hairB hres with h | h
          · exact absurd h hT0
          · exact h
        have hxy : p.rel dir 2 ≠ p.rel dir := pos_ne_of_ne p dir 2 1 (by decide)
        have hP2 : Pushed (t1'.world (p.rel dir 2)) = true := by simpa [St.get] using (hP _ hx2).1
        have hbsR : realBS (t1'.world (p.rel dir 2)) = true := by
          generalize t1'.world (p.rel dir 2) = b at hP2
          cases b <;> simp_all [Pushed, realBS]
        have hxR : t1'.view.real (p.rel dir 2) = true := real_pushed t1' _ hP2
        have hs : t1'.view.real ((p.rel dir 2).rel dir.opp) = false := by rw [hne]; exact real_air hair
        have hVb : ∀ q, t'.view.real q = true ↔
            ((q ≠ p.rel dir 2 ∧ t1'.view.real q = true) ∨ q = (p.rel dir 2).rel dir.opp) := by
          intro q
          rw [hne]
          by_cases hqy : q = p.rel dir
          · subst hqy
            have hw := hWd (p.rel dir 2) hx2
            have hb := hBd (p.rel dir 2) hx2
            rw [hne] at hw hb
            have hr : t'.view.real (p.rel dir) = true := by
              unfold View.real
              simp only [St.view, hw, hb, Option.map_some, BE.v, newB, nbe']
              exact hbsR
            exact ⟨fun _ => Or.inr rfl, fun _ => hr⟩
          · by_cases hqx : q = p.rel dir 2
            · subst hqx
              have hw := hWv (p.rel dir 2) hx2 (by
                intro x' hx'
                rw [hx1] at hx'
                have := List.mem_singleton.1 hx'
                subst this
                rw [hne]; exact hxy.symm) (fun h => by cases h)
              have hr : t'.view.real (p.rel dir 2) = false := real_air hw
              rw [hr]
              constructor
              · intro h; cases h
              · rintro (⟨h, -⟩ | h)
                · exact absurd rfl h
                · exact absurd h hxy
            · have hnT : q ∉ r.toPush := by rw [hx1]; simpa using hqx
              have hdx : ∀ x ∈ r.toPush, x.rel dir.opp ≠ q := by
                intro x hx
                rw [hx1] at hx
                have := List.mem_singleton.1 hx
                subst this
                rw [hne]; exact fun h => hqy h.symm
              have e1 := hWo q hnT hdx (fun h => by cases h)
              have e2 := hBo q hdx (fun h => by cases h)
              have hr : t'.view.real q = t1'.view.real q := by
                unfold View.real
                simp only [St.view, e1, e2]
              rw [hr]
              constructor
              · intro h; exact Or.inl ⟨hqx, h⟩
              · rintro (⟨-, h⟩ | h)
                · exact h
                · exact absurd h hqy
        have hca : ∀ q, t1'.view.real q = true → q ∈ L := fun q h => hnair_s q (real_ne_air h)
        have hcb : ∀ q, t'.view.real q = true → q ∈ L := fun q h => hsuppT q (real_ne_air h)
        have hty : t'.view.real (p.rel dir) = true := by
          rw [hVb]; right; rw [hne]
        have hyL : p.rel dir ∈ L := hcb _ hty
        have hs' : s.view.real (p.rel dir) = false := by
          rw [q2 _ hyL, q1 _ hyL]; rw [hne] at hs; exact hs
        have hEy : tEnd.view.real (p.rel dir) = true := by rw [← qE _ hyL]; exact hty
        have he0 : dir.axis = d.axis := hax (by
          have hfr := (mbCore_fresh p dir true false r t1' hT0).2
          rw [ht'] at hfr
          refine (hfr.of_bes (by rw [hE]; exact hq2.1)).mono ?_
          rw [hqs1.1, hq.1.1]; exact hsz)
        have := (Rear.single_move hCv.1 d dir.opp ((axis_opp' dir).trans he0) hca hcb hxR hs hVb).2
        simp only [hT0, hx1, ones, ite_false, List.map_cons, List.map_nil, List.filter_cons, List.filter_nil]
        simp
        omega

theorem tailR_goalKR (d : Dir) (hS : MbSplitB) (hC : MbCoreAVK') {n : Nat} {dir : Dir} {e : Bool} {p : Pos}
    {b0 : Nat} {s t4 u tEnd : St} {ms : BS} (hst : s.world p = BS.piston true dir e) (hsf : SlimeFree s) (hpre : PreK true dir p s t4)
    (hq : X.Qx t4 u) (hw0 : s.view.w p ≠ 0 → False) (hFs : Frame s tEnd) (hoosE : tEnd.oos = none)
    (hE : tEnd = ((tailR n dir p b0 true ms).run u).2) (hsz : s.bes.size ≤ t4.bes.size) : RetGoalR d dir s tEnd := by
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
      exact exit_okKR d hst hFs hpre (KeepK.trans hkeep (KeepK.of_fin hcp h hnwu hum))
  · rw [tailR_run_move n dir p b0 true ms u hcnd] at hE
    have hw : s.view.w p = 0 := by
      by_cases h : s.view.w p = 0
      · exact h
      · exact (hw0 h).elim
    exact pull_goalKR d hS hC hst hsf hpre hq hw hFs hoosE hE hsz

theorem tail_stickyKR (d : Dir) (hS : MbSplitB) (hC : MbCoreAVK') {n : Nat} {dir : Dir} {e : Bool} {p : Pos}
    {b0 : Nat} {s t4 tEnd : St} (hst : s.world p = BS.piston true dir e) (hsf : SlimeFree s) (hpre : PreK true dir p s t4)
    (r46 : s.view.w p ≠ 0 → ∃ b, t4.beAt (p.rel dir 2) = some b ∧ b.dir = dir ∧ b.extending = true ∧
      (t4.world (p.rel dir 2)).isMoving = true)
    (hact : ∀ j, t4.beMap (p.rel dir 2) = some j → t4.bes[j]!.removed = false →
      t4.bes[j]!.hasLevel = true ∧ t4.bes[j]!.progressO < 2)
    (hFs : Frame s tEnd) (hFs4 : Frame s t4) (hoosE : tEnd.oos = none) (hzE : zeroTicks tEnd = zeroTicks s)
    (hE : tEnd = ((tailS n dir p b0).run t4).2) (hsz : s.bes.size ≤ t4.bes.size) : RetGoalR d dir s tEnd := by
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
      refine tailR_goalKR d hS hC hst hsf hpre hq (fun hw => ?_) hFs hoosE hE hsz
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
          · refine exit_okKR d hst hFs hpre ?_
            rw [hE]
            exact KeepK.of_fin htwo h (nw_of_src (beAt_of_live t4 _ j hm hl) hsrc) (by rw [hpre.pre.wp]; rfl)
      · rw [if_neg hce] at hE
        refine tailR_goalKR d hS hC hst hsf hpre (X.Qx.refl t4) (fun hw => ?_) hFs hoosE hE hsz
        obtain ⟨b, hb, hdir, hext, -⟩ := r46 hw
        have h2 := beAt_of_live t4 _ j hm hl
        rw [hb] at h2
        have h3 : b = t4.bes[j]! := Option.some.inj h2
        apply hce
        rw [← h3, hdir, hext]
        simp [(beq_dir_iff dir dir).2 rfl]
  · have hnm : (t4.world (p.rel dir 2)).isMoving = false := by simpa using hmv
    rw [tailM_nm n dir p b0 _ hnm] at hE
    exact tailR_goalKR d hS hC hst hsf hpre (X.Qx.refl t4) (fun hw => by obtain ⟨b, -, -, -, hm⟩ := r46 hw; exact hmv hm) hFs hoosE hE hsz

theorem tail_nonstickyKR (d : Dir) {n : Nat} {dir : Dir} {e : Bool} {p : Pos} {b0 : Nat} {s t4 tEnd : St}
    (hst : s.world p = BS.piston false dir e) (hpre : PreK false dir p s t4)
    (hFs : Frame s tEnd) (hoosE : tEnd.oos = none)
    (hE : tEnd = ((retTail n false dir p b0).run t4).2) : RetGoalR d dir s tEnd := by
  have hcp : p.rel dir ≠ p := rel_ne_self' p dir
  rw [retTail_false] at hE
  have hE' : tEnd = ((setBlock n .removeBlock (p.rel dir) .air 3 512).run t4).2 := hE
  rcases sb_air n .removeBlock (p.rel dir) t4 hpre.pre.gs with h | h
  · exfalso; rw [← hE', hoosE] at h; simp at h
  · rw [← hE'] at h
    exact exit_okKR d hst hFs hpre (KeepK.of_fin hcp h (nw_of_rv hcp hpre.rv hpre.nwf) (by rw [hpre.pre.wp]; rfl))


def RetFactKR (d : Dir) : Prop :=
  ∀ n sticky dir e p b0 b1 (s : St), s.world p = BS.piston sticky dir e → Inv s → LowOK s → HasLv s → SlimeFree s →
    s.handling = true →
    s.oos = none → s.pistonSignal p dir = false → (b0 = 1 ∨ b0 = 2) →
    (pistonEv n sticky dir p b0 b1 |>.run s).2.oos = none →
    zeroTicks (pistonEv n sticky dir p b0 b1 |>.run s).2 = zeroTicks s →
    RetGoalR d dir s (pistonEv n sticky dir p b0 b1 |>.run s).2

theorem retFromKR (d : Dir) : MbSplitB → MbCoreAVK' → RetFactKR d := by
  intro hS hC n sticky dir e p b0 b1 s hst hinv hLow hLv hsf hh hoos hsig hb hres hz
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
    · exact tail_nonstickyKR d hst hpre hF0 hres hT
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
      have hsz : s.bes.size ≤ t4.bes.size := by
        have := (rb_retPrefix n true dir p b1 s).1
        rw [h4, h3, h2, h1]; exact this
      exact tail_stickyKR d hS hC hst hsf hpre r46 hact hF0 hFs4 hres hz hE hsz


end UM.Speed.Ret
