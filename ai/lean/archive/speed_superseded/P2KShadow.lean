/-
  UM.Speed.P2KShadow : K-version of `mbCoreAV'` : the shadow push is accounted for every class k containing the
  pistons, with S_k = number of pushed blocks of class k.
-/
import UM.Speed.P2KCore

namespace UM.Speed
open UM

theorem realK_false_cls {k : BType → Bool} {V : View} {q : Pos} (h : k (V.blk q).btype = false) :
    V.realK k q = false := by
  unfold View.realK; rw [h]; simp

/-- [E4'] the corrected statement of E4: extra hypotheses `BeOK t` (block-entity map sanity; part of `Inv`)
    and `t.world p ≠ air` (p is the piston cell); the pusher conjunct is stated for a piston cell. -/
def MbCoreAVK' : Prop :=
  ∀ p dir sticky ext r (t : St), LiveMv t → BeOK t → t.world p ≠ .air → resolve t p dir ext = some (true, r) →
    ((mbCore p dir sticky ext r).run t).1 = true →
    let t' := ((mbCore p dir sticky ext r).run t).2
    (∀ k : BType → Bool, k .piston = true → k .stickyPiston = true →
      AVK k (r.toPush.filter (fun x => k (t.world x).btype)).length
        (3 * (r.toPush.filter (fun x => k (t.world x).btype)).length +
          (if ext && r.toPush != [] && (t.world p == .piston sticky dir true) then 3 else 0))
        t.view t'.view) ∧
    LiveMv t' ∧ BeOK t' ∧ t'.world p = t.world p ∧ t'.beAt p = t.beAt p ∧
    (∀ q, t'.world q ≠ .air → t.world q ≠ .air ∨ (t'.world q).isMoving = true) ∧
    (ext = true → r.toPush ≠ [] →
      (∀ e, t.world p = .piston sticky dir e → t'.view.w p = if e then 3 else 0) ∧
      (∀ e, (wr t' p (.piston sticky dir e)).view.w p = if e then 3 else 0))

theorem mbCoreAVK' : MbCoreAVK' := by
  intro p dir sticky ext r t hlive hok hpa hres hrun t'
  obtain ⟨hd0, hnd, hlen, hP, hstart, hcl⟩ := resolve_facts t p dir ext r hres
  have hpT : p ∉ r.toPush := fun h => (hP p h).2 rfl
  obtain ⟨hok', hWd, hBd, hWv, hWa, hBa, hWo, hBo⟩ := mbCore_spec p dir sticky ext r t hok hnd hpT t' rfl hrun
  generalize hpd : (if ext = true then dir else dir.opp) = pd at *
  have hpd1 : ext = true → pd = dir := fun he => by rw [← hpd]; simp [he]
  have hnmT : ∀ x ∈ r.toPush, ∀ s f, t.world x ≠ .moving s f := fun x hx => Pushed_nm (hP x hx).1
  have hdnm : ∀ x ∈ r.toPush, ∀ s f, t.world (x.rel pd) ≠ .moving s f := by
    intro x hx s f
    rcases hcl x hx with h | h
    · exact hnmT _ h s f
    · intro e; have : t.get (x.rel pd) = t.world (x.rel pd) := rfl
      rw [this] at h; rw [h] at e; cases e
  have hstartnm : ext = true → ∀ s f, t.world (p.rel dir) ≠ .moving s f := by
    intro he s f
    subst he
    rcases resolve_start t p dir r hres hd0 with h | h
    · intro e
      have hh : t.world (p.rel dir) = .air := isAir_eq _ h
      rw [hh] at e; cases e
    · exact Pushed_nm h s f
  have hchg : ∀ z, (t'.world z = t.world z ∧ t'.beAt z = t.beAt z) ∨ (∀ s f, t.world z ≠ .moving s f) := by
    intro z
    by_cases hz : z ∈ r.toPush
    · exact Or.inr (hnmT z hz)
    by_cases hd : ∃ x ∈ r.toPush, x.rel pd = z
    · obtain ⟨x, hx, rfl⟩ := hd
      exact Or.inr (hdnm x hx)
    by_cases ha : ext = true ∧ z = p.rel dir
    · obtain ⟨he, rfl⟩ := ha
      exact Or.inr (hstartnm he)
    · exact Or.inl ⟨hWo z hz (fun x hx h => hd ⟨x, hx, h⟩) (fun he h => ha ⟨he, h⟩),
        hBo z (fun x hx h => hd ⟨x, hx, h⟩) (fun he h => ha ⟨he, h⟩)⟩
  have hzm : ∀ z, (t'.view.world z = t.view.world z ∧ t'.view.be z = t.view.be z) ∨
      (∀ s f, t.view.world z ≠ .moving s f) := by
    intro z
    rcases hchg z with ⟨h1, h2⟩ | h
    · left; exact ⟨h1, by simp only [St.view]; rw [h2]⟩
    · right; exact h
  have hbeDest : ∀ x ∈ r.toPush, t'.view.be (x.rel pd) = some ⟨t.world x, 0, ext, dir, false⟩ := by
    intro x hx
    simp only [St.view]; rw [hBd x hx]; rfl
  have hY : ∀ x ∈ r.toPush, t'.view.real (x.rel pd) = true ∧ t'.view.w (x.rel pd) = 3 := by
    intro x hx
    have hw : t'.view.world (x.rel pd) = .moving false dir := hWd x hx
    refine ⟨?_, ?_⟩
    · unfold View.real; rw [hw, hbeDest x hx]
      exact Pushed_real (hP x hx).1
    · unfold View.w; rw [hw, hbeDest x hx]; rfl
  have hV : ∀ x ∈ r.toPush, (∀ x' ∈ r.toPush, x'.rel pd ≠ x) → t'.view.real x = false := by
    intro x hx hnd'
    by_cases ha : ext = true ∧ x = p.rel dir
    · obtain ⟨he, rfl⟩ := ha
      unfold View.real
      show (match t'.world (p.rel dir) with
        | .moving .. => match (t'.beAt (p.rel dir)).map BE.v with
          | some b => realBS b.moved
          | none => false
        | st => realBS st) = false
      rw [hWa he, hBa he]; rfl
    · have := hWv x hx hnd' (fun he h => ha ⟨he, h⟩)
      unfold View.real
      show (match t'.world x with
        | .moving .. => match (t'.beAt x).map BE.v with
          | some b => realBS b.moved
          | none => false
        | st => realBS st) = false
      rw [this]; rfl
  have hppY : ∀ x ∈ r.toPush, x.rel pd ≠ p := by
    intro x hx h
    rcases hcl x hx with h' | h'
    · rw [h] at h'; exact hpT h'
    · rw [h] at h'; exact hpa h'
  have hparm : ext = true → p ≠ p.rel dir := fun _ h => rel_ne_self p dir 1 (by decide) h.symm
  have hVp : t'.world p = t.world p := hWo p hpT hppY (fun he h => hparm he h)
  have hBp : t'.beAt p = t.beAt p := hBo p hppY (fun he h => hparm he h)
  have hpush : ext = true → r.toPush ≠ [] → t.world p = .piston sticky dir true →
      t.view.w p = 0 ∧ t'.view.w p = 3 := by
    intro he hne hp
    have harm : p.rel dir ∈ r.toPush := by
      have := hstart hne
      rwa [if_pos he] at this
    have hz2 : p.rel dir 2 = (p.rel dir).rel pd := by rw [rel_two, hpd1 he]
    refine ⟨w_piston_nm t.view p sticky dir hp (fun s' f' => by rw [hz2]; exact hdnm _ harm s' f'), ?_⟩
    have hw : t'.view.world (p.rel dir 2) = .moving false dir := by
      show t'.world (p.rel dir 2) = _
      rw [hz2]; exact hWd _ harm
    have hb : t'.view.be (p.rel dir 2) = some ⟨t.world (p.rel dir), 0, true, dir, false⟩ := by
      rw [hz2, hbeDest _ harm, he]
    have := w_piston_mv t'.view p sticky dir (by show t'.world p = _; rw [hVp, hp]) false dir hw _ hb rfl rfl rfl
      (Pushed_real (hP _ harm).1)
    rw [this]; rfl
  have hwr : ext = true → r.toPush ≠ [] → ∀ e, (wr t' p (.piston sticky dir e)).view.w p = if e then 3 else 0 := by
    intro he hne e
    have harm : p.rel dir ∈ r.toPush := by
      have := hstart hne
      rwa [if_pos he] at this
    have hz2 : p.rel dir 2 = (p.rel dir).rel pd := by rw [rel_two, hpd1 he]
    have hne2 : p.rel dir 2 ≠ p := rel_ne_self p dir 2 (by decide)
    cases e
    · simp [View.w, St.view, wr, updFun]
    · have hw : (wr t' p (.piston sticky dir true)).view.world (p.rel dir 2) = .moving false dir := by
        show updFun t'.world p _ (p.rel dir 2) = _
        rw [updFun, if_neg hne2, hz2]; exact hWd _ harm
      have hb : (wr t' p (.piston sticky dir true)).view.be (p.rel dir 2) =
          some ⟨t.world (p.rel dir), 0, true, dir, false⟩ := by
        show (t'.beAt (p.rel dir 2)).map BE.v = _
        rw [hz2, hBd _ harm, he]; rfl
      have := w_piston_mv (wr t' p (.piston sticky dir true)).view p sticky dir
        (by show updFun t'.world p _ p = _; simp [updFun]) false dir hw _ hb rfl rfl rfl
        (Pushed_real (hP _ harm).1)
      rw [this]; rfl
  have hcI : (ext && r.toPush != [] && (t.world p == .piston sticky dir true)) = true ↔
      (ext = true ∧ r.toPush ≠ [] ∧ t.world p = .piston sticky dir true) := by
    simp [and_assoc]
  have hpp : ∀ G' : Nat, (G' = if (ext && r.toPush != [] && (t.world p == .piston sticky dir true)) = true then 3 else 0) →
      0 < G' → t'.view.real p = true := by
    intro G' hG hG0
    by_cases hc : (ext && r.toPush != [] && (t.world p == .piston sticky dir true)) = true
    · obtain ⟨_, _, hp⟩ := hcI.1 hc
      show t'.view.real p = true
      rw [real_of_nonmoving _ _ (by show ∀ s f, t'.world p ≠ _; rw [hVp, hp]; intro s f h; cases h)]
      show realBS (t'.world p) = true
      rw [hVp, hp]; rfl
    · rw [if_neg hc] at hG; omega
  have harmR : ext = true → t'.view.real (p.rel dir) = false := by
    intro he
    unfold View.real
    show (match t'.world (p.rel dir) with
      | .moving .. => match (t'.beAt (p.rel dir)).map BE.v with
        | some b => realBS b.moved
        | none => false
      | st => realBS st) = false
    rw [hWa he, hBa he]; rfl
  have hO : ∀ q, q ∉ r.toPush → (∀ x ∈ r.toPush, x.rel pd ≠ q) →
      (t'.view.real q = true → t.view.real q = true) ∧
      (t'.view.real q = true → t.view.w q +
        (if q = p then (if (ext && r.toPush != [] && (t.world p == .piston sticky dir true)) = true then 3 else 0) else 0)
          ≤ t'.view.w q) := by
    intro q hqT hqd
    by_cases ha : ext = true ∧ q = p.rel dir
    · obtain ⟨he, rfl⟩ := ha
      have := harmR he
      exact ⟨fun h => (by rw [this] at h; cases h), fun h => (by rw [this] at h; cases h)⟩
    · have h1 := hWo q hqT hqd (fun he h => ha ⟨he, h⟩)
      have h2 := hBo q hqd (fun he h => ha ⟨he, h⟩)
      have hv : t'.view.world q = t.view.world q ∧ t'.view.be q = t.view.be q :=
        ⟨h1, by simp only [St.view]; rw [h2]⟩
      refine ⟨fun h => by rw [← real_congr _ _ q hv.1 hv.2]; exact h, fun h => ?_⟩
      have hm := w_mono t.view t'.view q hv hzm
      by_cases hq : q = p
      · subst hq
        rw [if_pos rfl]
        by_cases hc : (ext && r.toPush != [] && (t.world q == .piston sticky dir true)) = true
        · obtain ⟨he, hne, hp⟩ := hcI.1 hc
          have := hpush he hne hp
          rw [if_pos hc]; omega
        · rw [if_neg hc]; omega
      · rw [if_neg hq]; omega
  refine ⟨?_, ?_, hok', hVp, hBp, ?_, fun hext hne => ⟨?_, hwr hext hne⟩⟩
  · intro k hk1 hk2
    have hdblk : ∀ x ∈ r.toPush, t'.view.blk (x.rel pd) = t.world x := by
      intro x hx
      have hw : t'.view.world (x.rel pd) = .moving false dir := hWd x hx
      unfold View.blk; rw [hw, hbeDest x hx]
    have hTnm : ∀ x ∈ r.toPush, t.view.blk x = t.world x := fun x hx =>
      blk_nm t.view x (fun s f => hnmT x hx s f)
    have hblkeq : ∀ q, q ∉ r.toPush → (∀ x ∈ r.toPush, x.rel pd ≠ q) → t'.view.real q = true →
        t.view.blk q = t'.view.blk q := by
      intro q hqT hqd hr
      by_cases ha : ext = true ∧ q = p.rel dir
      · obtain ⟨he, rfl⟩ := ha; rw [harmR he] at hr; cases hr
      · have h1 := hWo q hqT hqd (fun he h => ha ⟨he, h⟩)
        have h2 := hBo q hqd (fun he h => ha ⟨he, h⟩)
        have hv1 : t'.view.world q = t.view.world q := h1
        have hv2 : t'.view.be q = t.view.be q := by simp only [St.view]; rw [h2]
        unfold View.blk; rw [hv1, hv2]
    have hnk_of : ∀ x ∈ r.toPush, (∀ x' ∈ r.toPush.filter (fun x => k (t.world x).btype), x'.rel pd ≠ x.rel pd) →
        k (t.world x).btype = false := by
      intro x hx hnd'
      cases hh : k (t.world x).btype
      · rfl
      · exact absurd rfl (hnd' x (List.mem_filter.2 ⟨hx, by simpa using hh⟩))
    exact acq_moveK k t.view t'.view (r.toPush.filter (fun x => k (t.world x).btype)) pd
      (List.Pairwise.filter _ hnd)
      (fun x hx => by
        obtain ⟨hxT, hxk⟩ := List.mem_filter.1 hx
        have hxk' : k (t.world x).btype = true := by simpa using hxk
        exact ⟨realK_of (Pushed_realV _ _ (hP x hxT).1) (by rw [hTnm x hxT]; exact hxk'),
          Pushed_w0 _ _ (hP x hxT).1⟩)
      (fun x hx => by
        obtain ⟨hxT, hxk⟩ := List.mem_filter.1 hx
        rcases hcl x hxT with h | h
        · by_cases hk' : k (t.world (x.rel pd)).btype = true
          · right; exact List.mem_filter.2 ⟨h, by simpa using hk'⟩
          · left; exact realK_false_cls (by rw [hTnm _ h]; simpa using hk')
        · left
          have h' : t.view.world (x.rel pd) = .air := h
          simp [View.realK, Ret.real_air h'])
      (fun x hx => by
        obtain ⟨hxT, hxk⟩ := List.mem_filter.1 hx
        refine ⟨realK_of (hY x hxT).1 (by rw [hdblk x hxT]; simpa using hxk), (hY x hxT).2⟩)
      (fun x hx hnd' => by
        obtain ⟨hxT, _⟩ := List.mem_filter.1 hx
        by_cases hex : ∃ x' ∈ r.toPush, x'.rel pd = x
        · obtain ⟨x', hx', rfl⟩ := hex
          have hnk := hnk_of x' hx' hnd'
          exact realK_false_cls (by rw [hdblk x' hx']; exact hnk)
        · have := hV x hxT (fun x' hx' h => hex ⟨x', hx', h⟩)
          simp [View.realK, this])
      p (if (ext && r.toPush != [] && (t.world p == .piston sticky dir true)) = true then 3 else 0)
      (fun h => hpT (List.mem_filter.1 h).1)
      (fun x hx => hppY x (List.mem_filter.1 hx).1)
      (fun hG => by
        have hr := hpp _ rfl hG
        refine realK_of hr ?_
        have hc : (ext && r.toPush != [] && (t.world p == .piston sticky dir true)) = true := Classical.byContradiction fun hc => by rw [if_neg hc] at hG; omega
        obtain ⟨_, _, hp⟩ := hcI.1 hc
        rw [blk_nm _ _ (by show ∀ s f, t'.world p ≠ _; rw [hVp, hp]; intro s f h; cases h)]
        show k (t'.world p).btype = true
        rw [hVp, hp]; cases sticky <;> simp [BS.btype, hk1, hk2])
      (fun q hqT hqd => by
        by_cases hA : ∃ x ∈ r.toPush, x.rel pd = q
        · obtain ⟨x, hx, rfl⟩ := hA
          have hnk := hnk_of x hx (fun x' hx' => hqd x' hx')
          have : t'.view.realK k (x.rel pd) = false := realK_false_cls (by rw [hdblk x hx]; exact hnk)
          exact ⟨fun h => (by rw [this] at h; cases h), fun h => (by rw [this] at h; cases h)⟩
        · by_cases hqT' : q ∈ r.toPush
          · have := hV q hqT' (fun x' hx' h => hA ⟨x', hx', h⟩)
            have h2 : t'.view.realK k q = false := by simp [View.realK, this]
            exact ⟨fun h => (by rw [h2] at h; cases h), fun h => (by rw [h2] at h; cases h)⟩
          · have hqd' : ∀ x ∈ r.toPush, x.rel pd ≠ q := fun x hx h => hA ⟨x, hx, h⟩
            have hO0 := hO q hqT' hqd'
            refine ⟨fun h => realK_of (hO0.1 (realK_real h)) ?_, fun h => ?_⟩
            · rw [hblkeq q hqT' hqd' (realK_real h)]; exact realK_cls h
            · exact hO0.2 (realK_real h))
  · intro q hq
    by_cases hd : ∃ x ∈ r.toPush, x.rel pd = q
    · obtain ⟨x, hx, rfl⟩ := hd
      rw [hWd x hx]; rfl
    by_cases ha : ext = true ∧ q = p.rel dir
    · obtain ⟨he, rfl⟩ := ha
      rw [hWa he]; rfl
    have h2 := hBo q (fun x hx h => hd ⟨x, hx, h⟩) (fun he h => ha ⟨he, h⟩)
    rw [h2] at hq
    have hm := hlive q hq
    have hqT : q ∉ r.toPush := fun h => by
      cases hh : t.world q with
      | moving s f => exact hnmT q h s f hh
      | _ => rw [hh] at hm; cases hm
    rw [hWo q hqT (fun x hx h => hd ⟨x, hx, h⟩) (fun he h => ha ⟨he, h⟩)]
    exact hm
  · intro q hq
    by_cases hd : ∃ x ∈ r.toPush, x.rel pd = q
    · obtain ⟨x, hx, rfl⟩ := hd
      right; rw [hWd x hx]; rfl
    by_cases ha : ext = true ∧ q = p.rel dir
    · obtain ⟨he, rfl⟩ := ha
      right; rw [hWa he]; rfl
    by_cases hqT : q ∈ r.toPush
    · exfalso; apply hq
      exact hWv q hqT (fun x hx h => hd ⟨x, hx, h⟩) (fun he h => ha ⟨he, h⟩)
    · left
      rw [← hWo q hqT (fun x hx h => hd ⟨x, hx, h⟩) (fun he h => ha ⟨he, h⟩)]
      exact hq
  · intro e hpe
    by_cases hp : e = true
    · subst hp
      exact (hpush hext hne hpe).2
    · have : e = false := by simpa using hp
      subst this
      simp [View.w, St.view, hVp, hpe]

end UM.Speed
