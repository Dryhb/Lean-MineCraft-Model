import UM.Speed.P2RetPre
import UM.Speed.P2Shadow

namespace UM.Speed.Ret
open UM UM.Speed

theorem beq_dir_iff (a b : Dir) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

theorem ite_le3 (c : Prop) [Decidable c] (n : Nat) : (if c then 3 - n else 0) ≤ 3 := by
  split <;> omega

theorem w_le3 (V : View) (p : Pos) : V.w p ≤ 3 := by
  unfold View.w
  cases V.world p with
  | moving s f =>
    simp only
    cases V.be p with
    | none => simp
    | some b => simp [rem]
  | piston s f e =>
    cases e
    · simp
    · simp only
      cases V.world (p.rel f 2) <;> cases V.be (p.rel f 2) <;> simp [ite_le3, rem]
  | _ => simp

theorem AV_of_Qs' {a b : St} (h : Qs a b) : AV 0 0 a.view b.view := by
  intro u L _ _ _ _
  have hw : ∀ p, CR (a.view.world p) (b.view.world p) := h.2.2
  have hb : ∀ p, a.view.be p = b.view.be p := fun p => by simp [St.view, h.2.1 p]
  obtain ⟨c1, c2⟩ := cnt_le_of_cr hw hb L
  refine ⟨c1, fun he => ?_⟩
  obtain ⟨hr, hp⟩ := c2 he
  refine ⟨?_, by omega⟩
  have : phi L u b.view = phi L u a.view := by
    rw [phi_eq, phi_eq]
    apply sumL_congr
    intro p hp; rw [hr p hp]
  omega

theorem w_ne_zero_two (V : View) (p : Pos) (sticky : Bool) (dir : Dir) (e : Bool)
    (h : V.world p = BS.piston sticky dir e) (hw : V.w p ≠ 0) :
    ∃ b, (V.world (p.rel dir 2)).isMoving = true ∧ V.be (p.rel dir 2) = some b ∧ b.extending = true ∧ b.dir = dir := by
  unfold View.w at hw
  rw [h] at hw
  cases e
  · simp at hw
  · simp only at hw
    cases hz : V.world (p.rel dir 2) with
    | moving a f =>
      rw [hz] at hw
      cases hb : V.be (p.rel dir 2) with
      | none => rw [hb] at hw; simp at hw
      | some b =>
        rw [hb] at hw
        simp only at hw
        by_cases hc : (b.extending && b.dir == dir && !b.source && realBS b.moved) = true
        · simp only [Bool.and_eq_true] at hc
          exact ⟨b, rfl, rfl, hc.1.1.1, (beq_dir_iff _ _).1 hc.1.1.2⟩
        · rw [if_neg hc] at hw; exact absurd rfl hw
    | _ => rw [hz] at hw; simp at hw


theorem hw_moving (E : St) (p : Pos) (sticky : Bool) (dir : Dir) (be : BE)
    (hw : E.world p = .moving sticky dir) (hb : E.beAt p = some be) :
    E.view.w p = 3 - be.progress ∧ E.view.real p = realBS be.moved := by
  constructor
  · unfold View.w; simp [St.view, hw, hb, BE.v, rem]
  · unfold View.real; simp [St.view, hw, hb, BE.v]

theorem av_of_rl {sticky : Bool} {dir : Dir} {e : Bool} {p : Pos} {s E : St}
    (hst : s.world p = BS.piston sticky dir e) (hrl : Rl p s E)
    (hwp : E.world p = .moving sticky dir)
    (hbp : ∃ be, E.beAt p = some be ∧ be.progress = 0 ∧ realBS be.moved = true) :
    AV 0 (3 - s.view.w p) s.view E.view := by
  obtain ⟨be, hbe, hprog, hreal⟩ := hbp
  have hh := hw_moving E p sticky dir be hwp hbe
  refine AV_rel s.view E.view p (3 - s.view.w p) ?_ ?_ ?_ ?_
  · intro q hq
    rcases hrl q hq with ⟨hc, hbq⟩ | ⟨hw, hn⟩
    · left; exact ⟨hc, by simp [St.view, hbq]⟩
    · right; exact ⟨hw, by simp [St.view, hn]⟩
  · intro s' f' h; simp [St.view, hst] at h
  · intro hr
    refine ⟨pw_real_piston sticky dir e s.view p (by simpa [St.view] using hst), ?_⟩
    rw [hh.1, hprog]
    have := w_le3 s.view p
    omega
  · intro _
    rw [hh.2]; exact hreal

theorem goal_of_rl {sticky : Bool} {dir : Dir} {e : Bool} {p : Pos} {s E : St}
    (hst : s.world p = BS.piston sticky dir e) (hF : Frame s E) (hrl : Rl p s E)
    (hwp : E.world p = .moving sticky dir)
    (hbp : ∃ be, E.beAt p = some be ∧ be.progress = 0 ∧ realBS be.moved = true) :
    Acq 0 (3 - s.view.w p) s E :=
  Acq_of_AV hF (av_of_rl hst hrl hwp hbp)

/-- what a step keeps of the piston cell. -/
def Keep (p : Pos) (a b : St) : Prop := Rl p a b ∧ b.world p = a.world p ∧ b.beAt p = a.beAt p

theorem Keep.refl (p : Pos) (a : St) : Keep p a a :=
  ⟨fun _ _ => Or.inl ⟨CR_refl _, rfl⟩, rfl, rfl⟩

theorem Keep.trans {p : Pos} {a b c : St} (h1 : Keep p a b) (h2 : Keep p b c) : Keep p a c :=
  ⟨Rl.trans h1.1 h2.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem Keep.of_qx {p : Pos} {a b : St} (h : X.Qx a b) (hm : (a.world p).isMoving = true) : Keep p a b :=
  ⟨Rl.of_qx p h, X.CR_from_moving (h.1.2.2 p) hm, h.1.2.1 p⟩

theorem Keep.of_qs {p : Pos} {a b : St} (h : Qs a b) (hm : (a.world p).isMoving = true) : Keep p a b :=
  ⟨fun q _ => Or.inl ⟨h.2.2 q, (h.2.1 q).symm⟩, X.CR_from_moving (h.2.2 p) hm, h.2.1 p⟩

theorem Keep.of_fin {p x : Pos} {a b : St} (hx : x ≠ p) (h : Fin x a b) (hm : (a.world p).isMoving = true) :
    Keep p a b :=
  ⟨Rl.of_fin hx h, X.CR_from_moving (h.1 p (Ne.symm hx)).1 hm, (h.1 p (Ne.symm hx)).2.symm⟩

theorem exit_ok {sticky : Bool} {dir : Dir} {e : Bool} {p : Pos} {s t E : St}
    (hst : s.world p = BS.piston sticky dir e) (hF : Frame s E) (hpre : Pre sticky dir p s t)
    (hk : Keep p t E) :
    ∃ S P, S ≤ 12 * P ∧ Acct S P 0 s E := by
  have hwp : E.world p = .moving sticky dir := by rw [hk.2.1]; exact hpre.wp
  have hbp : ∃ be, E.beAt p = some be ∧ be.progress = 0 ∧ realBS be.moved = true := by
    obtain ⟨be, h1, h2, h3⟩ := hpre.bp
    exact ⟨be, by rw [hk.2.2]; exact h1, h2, h3⟩
  refine ⟨0, 0, by omega, (Acq_iff 0 0 s E).2 ?_⟩
  exact (goal_of_rl hst hF (Rl.trans hpre.rl hk.1) hwp hbp).mono (by omega)


/-- [E2'] (same statement as `MbSplit'` of `P2Erase`): `MbSplit` with `BeOK` carried along. -/
def MbSplitB : Prop :=
  ∀ n p dir sticky ext (t : St), LiveMv t → BeOK t →
    ((moveBlocks (n+1) p dir sticky ext).run t).2.oos.isSome = true ∨
    (((moveBlocks (n+1) p dir sticky ext).run t).1 = false ∧ Qs t ((moveBlocks (n+1) p dir sticky ext).run t).2) ∨
    (((moveBlocks (n+1) p dir sticky ext).run t).1 = true ∧
      ∃ t1 r, Qs t t1 ∧ (ext = true → t1 = t) ∧ LiveMv t1 ∧ BeOK t1 ∧ resolve t1 p dir ext = some (true, r) ∧
        ((mbCore p dir sticky ext r).run t1).1 = true ∧
        Qs ((mbCore p dir sticky ext r).run t1).2 ((moveBlocks (n+1) p dir sticky ext).run t).2)

theorem moveBlocks_zero (p : Pos) (dir : Dir) (sticky ext : Bool) (s : St) :
    ((moveBlocks 0 p dir sticky ext).run s).2.oos.isSome = true := by
  rw [moveBlocks.eq_1]; exact outOfFuel_oos (α := Bool) s

theorem pull_goal (hS : MbSplitB) (hC : MbCoreAV') (hA : AVcomp) {n : Nat} {dir : Dir} {e : Bool} {p : Pos}
    {s t4 u tEnd : St} (hst : s.world p = BS.piston true dir e) (hpre : Pre true dir p s t4)
    (hq : X.Qx t4 u) (hw0 : s.view.w p = 0) (hFs : Frame s tEnd) (hoosE : tEnd.oos = none)
    (hE : tEnd = ((moveBlocks n p dir true false).run u).2) :
    ∃ S P, S ≤ 12 * P ∧ Acct S P 0 s tEnd := by
  have hgsu : GS u := (Qy.of_Qx (p.rel dir) hq).gs hpre.gs
  have hkeep : Keep p t4 u := Keep.of_qx hq (by rw [hpre.wp]; rfl)
  have hup : u.world p = .moving true dir := by rw [hkeep.2.1, hpre.wp]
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
    · exact exit_ok hst hFs hpre (Keep.trans hkeep (by rw [hE]; exact Keep.of_qs hq2 hum))
    · have hrlu : Rl p s u := Rl.trans hpre.rl (Rl.of_qx p hq)
      have hnair_u : ∀ q, u.world q ≠ .air → s.world q ≠ .air := by
        intro q hqa
        by_cases hqp : q = p
        · subst hqp; rw [hst]; intro h; cases h
        · rcases hrlu q hqp with ⟨hc, _⟩ | ⟨hw, _⟩
          · intro h; rw [h] at hc; exact hqa (CR_air_l hc)
          · exact absurd hw hqa
      have hnair_t1 : ∀ q, t1'.world q ≠ .air → u.world q ≠ .air := by
        intro q h hu; apply h
        have := hqs1.2.2 q; rw [hu] at this; exact CR_air_l this
      have hp1 : t1'.world p = .moving true dir := by
        have := X.CR_from_moving (hqs1.2.2 p) hum; rw [this, hup]
      have hpne : t1'.world p ≠ .air := by rw [hp1]; intro h; cases h
      have hC' := hC p dir true false r t1' hl1 hb1 hpne hres hmc
      obtain ⟨hAV, -, -, -, -, hcov, -⟩ := hC'
      -- the pieces
      obtain ⟨be, hbe, hprog, hreal⟩ := hpre.bp
      have hbe_u : u.beAt p = some be := by rw [hkeep.2.2]; exact hbe
      have av1 : AV 0 (3 - s.view.w p) s.view u.view :=
        av_of_rl hst hrlu hup ⟨be, hbe_u, hprog, hreal⟩
      rw [hw0] at av1
      have av2 : AV 0 0 u.view t1'.view := AV_of_Qs' hqs1
      have av4 : AV 0 0 (((mbCore p dir true false r).run t1').2).view tEnd.view := by
        rw [hE]; exact AV_of_Qs' hq2
      have c1 := hA 0 (3 - 0) 0 0 s.view u.view t1'.view av1 av2 (fun q h => Or.inl (hnair_u q h))
      have c2 := hA (0+0) (3 - 0 + 0) _ _ s.view t1'.view _ c1 hAV
        (fun q h => Or.inl (hnair_u q (hnair_t1 q h)))
      have c3 := hA (0+0+r.toPush.length) (3 - 0 + 0 + _) 0 0 s.view _ tEnd.view c2 av4 (by
        intro q h
        rcases hcov q h with h' | h'
        · exact Or.inl (hnair_u q (hnair_t1 q h'))
        · right
          have := X.CR_from_moving (hq2.2.2 q) h'
          show tEnd.world q ≠ BS.air
          rw [hE, this]
          intro hh; rw [hh] at h'; cases h')
      have hacq := Acq_of_AV hFs c3
      obtain ⟨hd0, hnd, hlen, -⟩ := resolve_facts t1' p dir false r hres
      by_cases hS0 : r.toPush.length = 0
      · refine ⟨r.toPush.length, 0, by omega, (Acq_iff _ 0 s tEnd).2 ?_⟩
        refine (hacq.mono (by omega)).relaxS ?_
        omega
      · refine ⟨r.toPush.length, 1, by omega, (Acq_iff _ 1 s tEnd).2 ?_⟩
        have : 0 + 0 + r.toPush.length + 0 = r.toPush.length := by omega
        rw [this] at hacq
        exact hacq.mono (by omega)


theorem getBE_run_live (c : Pos) (t : St) (j : Nat) (hm : t.beMap c = some j) (hl : t.bes[j]!.removed = false) :
    (getBE c).run t = (some j, t) := by
  unfold getBE
  rw [X.getA']
  simp only [hm, hl, Bool.false_eq_true, if_false]
  rfl

theorem tailR_goal (hS : MbSplitB) (hC : MbCoreAV') (hA : AVcomp) {n : Nat} {dir : Dir} {e : Bool} {p : Pos}
    {b0 : Nat} {s t4 u tEnd : St} {ms : BS} (hst : s.world p = BS.piston true dir e) (hpre : Pre true dir p s t4)
    (hq : X.Qx t4 u) (hw0 : s.view.w p ≠ 0 → False) (hFs : Frame s tEnd) (hoosE : tEnd.oos = none)
    (hE : tEnd = ((tailR n dir p b0 true ms).run u).2) :
    ∃ S P, S ≤ 12 * P ∧ Acct S P 0 s tEnd := by
  have hcp : p.rel dir ≠ p := rel_ne_self' p dir
  have hgsu : GS u := (Qy.of_Qx (p.rel dir) hq).gs hpre.gs
  have hkeep : Keep p t4 u := Keep.of_qx hq (by rw [hpre.wp]; rfl)
  have hup : u.world p = .moving true dir := by rw [hkeep.2.1, hpre.wp]
  have hum : (u.world p).isMoving = true := by rw [hup]; rfl
  by_cases hcnd : (b0 != 1 || ms.isAir || !u.isPushable ms (p.rel dir 2) dir.opp false dir
     || (ms.pushReaction != .pushPull && ms.btype != .piston && ms.btype != .stickyPiston)) = true
  · rw [tailR_run_set n dir p b0 true ms u hcnd] at hE
    rcases sb_air n .removeBlock (p.rel dir) u hgsu with h | h
    · exfalso; rw [← hE, hoosE] at h; simp at h
    · rw [← hE] at h
      exact exit_ok hst hFs hpre (Keep.trans hkeep (Keep.of_fin hcp h hum))
  · rw [tailR_run_move n dir p b0 true ms u hcnd] at hE
    have hw : s.view.w p = 0 := by
      by_cases h : s.view.w p = 0
      · exact h
      · exact (hw0 h).elim
    exact pull_goal hS hC hA hst hpre hq hw hFs hoosE hE


theorem beAt_some_live (t : St) (c : Pos) (b : BE) (h : t.beAt c = some b) :
    ∃ j, t.beMap c = some j ∧ t.bes[j]!.removed = false ∧ t.bes[j]! = b := by
  unfold St.beAt at h
  cases hm : t.beMap c with
  | none => simp [hm] at h
  | some j =>
    simp only [hm] at h
    by_cases hr : t.bes[j]!.removed = true
    · simp [hr] at h
    · have hr' : t.bes[j]!.removed = false := by simpa using hr
      simp [hr'] at h
      exact ⟨j, rfl, hr', h⟩

theorem tail_sticky (hS : MbSplitB) (hC : MbCoreAV') (hA : AVcomp) {n : Nat} {dir : Dir} {e : Bool} {p : Pos}
    {b0 : Nat} {s t4 tEnd : St} (hst : s.world p = BS.piston true dir e) (hpre : Pre true dir p s t4)
    (r46 : s.view.w p ≠ 0 → ∃ b, t4.beAt (p.rel dir 2) = some b ∧ b.dir = dir ∧ b.extending = true ∧
      (t4.world (p.rel dir 2)).isMoving = true)
    (hFs : Frame s tEnd) (hFs4 : Frame s t4) (hoosE : tEnd.oos = none) (hzE : zeroTicks tEnd = zeroTicks s)
    (hE : tEnd = ((tailS n dir p b0).run t4).2) :
    ∃ S P, S ≤ 12 * P ∧ Acct S P 0 s tEnd := by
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
      refine tailR_goal hS hC hA hst hpre hq (fun hw => ?_) hFs hoosE hE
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
          rcases ft_spec k t4 j (p.rel dir 2) hpre.gs hm hl with h | h | h | h
          · exfalso; rw [← hE, hoosE] at h; simp at h
          · exfalso
            have := zeroTicks_mono hFs4.1
            rw [← hE] at h; omega
          · refine exit_ok hst hFs hpre ?_
            rw [hE, h]; exact Keep.refl p t4
          · refine exit_ok hst hFs hpre ?_
            rw [hE]; exact Keep.of_fin htwo h (by rw [hpre.wp]; rfl)
      · rw [if_neg hce] at hE
        refine tailR_goal hS hC hA hst hpre (X.Qx.refl t4) (fun hw => ?_) hFs hoosE hE
        obtain ⟨b, hb, hdir, hext, -⟩ := r46 hw
        have h2 := beAt_of_live t4 _ j hm hl
        rw [hb] at h2
        have h3 : b = t4.bes[j]! := Option.some.inj h2
        apply hce
        rw [← h3, hdir, hext]
        simp [(beq_dir_iff dir dir).2 rfl]
  · have hnm : (t4.world (p.rel dir 2)).isMoving = false := by simpa using hmv
    rw [tailM_nm n dir p b0 _ hnm] at hE
    exact tailR_goal hS hC hA hst hpre (X.Qx.refl t4) (fun hw => by obtain ⟨b, -, -, -, hm⟩ := r46 hw; exact hmv hm) hFs hoosE hE

theorem tail_nonsticky {n : Nat} {dir : Dir} {e : Bool} {p : Pos} {b0 : Nat} {s t4 tEnd : St}
    (hst : s.world p = BS.piston false dir e) (hpre : Pre false dir p s t4)
    (hFs : Frame s tEnd) (hoosE : tEnd.oos = none)
    (hE : tEnd = ((retTail n false dir p b0).run t4).2) :
    ∃ S P, S ≤ 12 * P ∧ Acct S P 0 s tEnd := by
  have hcp : p.rel dir ≠ p := rel_ne_self' p dir
  rw [retTail_false] at hE
  have hE' : tEnd = ((setBlock n .removeBlock (p.rel dir) .air 3 512).run t4).2 := hE
  rcases sb_air n .removeBlock (p.rel dir) t4 hpre.gs with h | h
  · exfalso; rw [← hE', hoosE] at h; simp at h
  · rw [← hE'] at h
    exact exit_ok hst hFs hpre (Keep.of_fin hcp h (by rw [hpre.wp]; rfl))

end UM.Speed.Ret
