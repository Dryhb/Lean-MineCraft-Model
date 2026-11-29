/-
  UM.Speed.P2RLoop : the block-event loop with move records and rear sums; `p2R_of`.
-/
import UM.Speed.P2R

namespace UM.Speed
open UM

def EvFactRP (d : Dir) : Prop :=
  ∀ k st p b0 b1 (s : St), s.world p = st → Inv3' s → SlimeFreeS s → s.handling = true → s.oos = none →
    (triggerEvent k st p b0 b1 |>.run s).2.oos = none →
    zeroTicks (triggerEvent k st p b0 b1 |>.run s).2 = zeroTicks s →
    EvConcl d st s (triggerEvent k st p b0 b1 |>.run s).2

theorem evFactRP (d : Dir) : EvFactRP d :=
  evFactR d (extFromK' qsSetBlock mbSplit mbCoreAVK') qsSetBlock mbSplit
    (Ret.retFromKR d (fun n p dir sticky ext t h1 h2 => mbSplit' n p dir sticky ext t h1 h2) mbCoreAVK')

theorem ones_append' (M1 M2 : List (List BS)) : ones (M1 ++ M2) = ones M1 + ones M2 := by
  unfold ones; rw [List.filter_append, List.length_append]

theorem cnt_of_acct {S P : Nat} {a b : St} (hA : AcctK allT S P 0 a b) :
    ∀ L, Cov L a b → cnt L b.view ≤ cnt L a.view := fun L c => by
  have := (hA ⟨0, 0, 0⟩ L ⟨by decide, by decide, by decide⟩ c).1
  rwa [cntK_all, cntK_all] at this

theorem rear_comp {d : Dir} {s m b : St} {o1 o2 : Int} (f1 : Frame s m) (f2 : Frame m b)
    (c1 : ∀ L, Cov L s m → cnt L m.view ≤ cnt L s.view) (c2 : ∀ L, Cov L m b → cnt L b.view ≤ cnt L m.view)
    (r1 : ∀ L, Cov L s m → cnt L m.view = cnt L s.view → rearSum L m.view d ≤ rearSum L s.view d + o1)
    (r2 : ∀ L, Cov L m b → cnt L b.view = cnt L m.view → rearSum L b.view d ≤ rearSum L m.view d + o2) :
    ∀ L, Cov L s b → cnt L b.view = cnt L s.view → rearSum L b.view d ≤ rearSum L s.view d + (o1 + o2) := by
  intro L hc he
  obtain ⟨h1, h2⟩ := cov_split hc f1 f2
  have a1 := c1 L h1
  have a2 := c2 L h2
  have e1 : cnt L m.view = cnt L s.view := by omega
  have e2 : cnt L b.view = cnt L m.view := by omega
  have := r1 L h1 e1
  have := r2 L h2 e2
  omega

/-! ## the block entity heap along the loop -/

theorem rbp_refl (s : St) : RBp s s := ⟨Nat.le_refl _, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

theorem rbp_trans {a b c : St} (h : RBp a b) (k : RBp b c) : RBp a c :=
  ⟨Nat.le_trans h.1 k.1, fun i hi => by
    have h1 := h.2 i hi
    have h2 := k.2 i (Nat.lt_of_lt_of_le hi h.1)
    exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
      h2.2.2.2.2.trans h1.2.2.2.2⟩⟩

theorem rbp_of_eq {a b : St} (h : b.bes = a.bes) : RBp a b :=
  ⟨by rw [h]; exact Nat.le_refl _, fun i _ => by rw [h]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

theorem ph2_rbp (hB1 : ∀ k st p b0 b1 (s : St), RBp s (triggerEvent k st p b0 b1 |>.run s).2) :
    ∀ n (s : St), RBp s (ph2 n s) := by
  intro n
  induction n with
  | zero =>
    intro s
    have : ph2 0 s = (setOos "fuel" |>.run s).2 := by
      show ((runBlockEvents 0).run s).2 = _
      rw [runBlockEvents.eq_1]
    rw [this]
    unfold setOos
    change RBp s (if s.oos.isNone = true then ({ s with oos := some "fuel" } : St) else s)
    split <;> exact rbp_of_eq rfl
  | succ k ih =>
    intro s
    cases hev : s.events with
    | nil =>
      have : ph2 (k+1) s = s := by
        show ((runBlockEvents (k+1)).run s).2 = s
        rw [rbe_nil k s hev]
      rw [this]; exact rbp_refl s
    | cons e rest =>
      have hrun : ph2 (k+1) s = ph2 k (if (s.get e.pos).btype = e.type then
          (triggerEvent k (s.get e.pos) e.pos e.b0 e.b1 |>.run { s with events := rest }).2
        else { s with events := rest }) := by
        show ((runBlockEvents (k+1)).run s).2 = ((runBlockEvents k).run _).2
        rw [rbe_cons k s e rest hev]
      rw [hrun]
      have h1 : RBp s (if (s.get e.pos).btype = e.type then
          (triggerEvent k (s.get e.pos) e.pos e.b0 e.b1 |>.run { s with events := rest }).2
        else { s with events := rest }) := by
        split
        · exact rbp_trans (rbp_of_eq (a := s) (b := { s with events := rest }) rfl) (hB1 _ _ _ _ _ _)
        · exact rbp_of_eq rfl
      exact rbp_trans h1 (ih _)

/-! ## axis of the blocks moved by one event -/

theorem axis_event {ax : Axis} {s s2 F : St} (hAx : AxisStep ax s F) (hRB : RBp s2 F) {id : Nat}
    (hge : s.bes.size ≤ id) {be : BE} (hbe : s2.bes[id]? = some be) (hsrc : be.source = false)
    {dir : Dir} (hdir : be.dir = dir) : dir.axis = ax := by
  have hlt : id < s2.bes.size := (Array.getElem?_eq_some_iff.1 hbe).1
  have hb : s2.bes[id]! = be := by simp [getElem!_def, hbe]
  have hfix := hRB.2 id hlt
  have hlt' : id < F.bes.size := Nat.lt_of_lt_of_le hlt hRB.1
  have hF' : F.bes[id] = F.bes[id]! := by simp [getElem!_def, Array.getElem?_eq_getElem hlt']
  rw [hb] at hfix
  have := hAx id hge hlt' (by rw [hF', hfix.2.2.2.2]; exact hsrc)
  rw [hF', hfix.2.2.1, hdir] at this
  exact this

theorem axis_suf {ax : Axis} {s s2 F : St} (hAx : AxisStep ax s F) (hsz : s.bes.size ≤ s2.bes.size) :
    AxisStep ax s2 F := fun id hid => hAx id (Nat.le_trans hsz hid)

/-! ## the loop -/

theorem p2R_loop (d : Dir) (hEv : EvFactRP d) (hSl : SlimeEv) (hB : BEFixEv) :
    ∀ n (s : St), Inv3' s → SlimeFreeS s → SlimeFreeBE s → s.handling = true → s.oos = none → (ph2 n s).oos = none →
      NZ s (ph2 n s) → AxisStep d.axis s (ph2 n s) →
      ∃ M, MovesOK M ∧ (∀ kk : BType → Bool, PK kk → AcctK kk (sumK kk M) M.length 0 s (ph2 n s)) ∧
        ∀ L, Cov L s (ph2 n s) → cnt L (ph2 n s).view = cnt L s.view →
          rearSum L (ph2 n s).view d ≤ rearSum L s.view d + (ones M : Int) := by
  intro n
  induction n with
  | zero =>
    intro s _ _ _ _ hoos h2 _ _
    exfalso
    have : ph2 0 s = (setOos "fuel" |>.run s).2 := by
      show ((runBlockEvents 0).run s).2 = _
      rw [runBlockEvents.eq_1]
    rw [this] at h2
    unfold setOos at h2
    change (if s.oos.isNone = true then ({ s with oos := some "fuel" } : St) else s).oos = none at h2
    rw [hoos] at h2
    simp at h2
  | succ k ih =>
    intro s hinv hsf hbe hh hoos hoos2 hnz hAx
    cases hev : s.events with
    | nil =>
      have : ph2 (k+1) s = s := by
        show ((runBlockEvents (k+1)).run s).2 = s
        rw [rbe_nil k s hev]
      rw [this]
      refine ⟨[], movesOK_nil, fun kk _ => acctK_refl kk s, fun L _ _ => ?_⟩
      simp only [ones, List.filter_nil, List.length_nil]
      omega
    | cons e rest =>
      have hrun : ph2 (k+1) s = ph2 k (if (s.get e.pos).btype = e.type then
          (triggerEvent k (s.get e.pos) e.pos e.b0 e.b1 |>.run { s with events := rest }).2
        else { s with events := rest }) := by
        show ((runBlockEvents (k+1)).run s).2 = ((runBlockEvents k).run _).2
        rw [rbe_cons k s e rest hev]
      generalize hs2 : (if (s.get e.pos).btype = e.type then
          (triggerEvent k (s.get e.pos) e.pos e.b0 e.b1 |>.run { s with events := rest }).2
        else { s with events := rest }) = s2 at hrun
      rw [hrun] at hoos2 hnz hAx ⊢
      have hF1 : Frame s { s with events := rest } := frame_of_q ⟨rfl, rfl, rfl, rfl⟩
      have hFin := frameSpec.2.1 k s2
      have hzm := zeroTicks_mono hFin.1
      have hoos2' : s2.oos = none := by
        cases h' : s2.oos with
        | none => rfl
        | some x => exfalso; have := hFin.2.2 (by rw [h']; rfl); rw [hoos2] at this; simp at this
      have hnz' : zeroTicks (ph2 k s2) = zeroTicks s := hnz
      have hz1 : zeroTicks { s with events := rest } = zeroTicks s := rfl
      have hRBF : RBp s2 (ph2 k s2) := ph2_rbp hB.1 k s2
      have hI' : Inv3' { s with events := rest } :=
        ⟨inv''_same hinv.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hinv.2⟩
      have main : Inv3' s2 ∧ (SlimeFreeS s2 ∧ SlimeFreeBE s2) ∧ s2.handling = true ∧ Frame s s2 ∧ zeroTicks s2 = zeroTicks s ∧
          ∃ M, MovesOK M ∧ (∀ kk : BType → Bool, PK kk → AcqK kk (sumK kk M) (3 * (sumK kk M + M.length)) s s2) ∧
            (∀ L, Cov L s s2 → cnt L s2.view = cnt L s.view →
              rearSum L s2.view d ≤ rearSum L s.view d + (ones M : Int)) ∧
            s.bes.size ≤ s2.bes.size := by
        by_cases hc : (s.get e.pos).btype = e.type
        · rw [if_pos hc] at hs2
          have hF2 := frame_ev k (s.get e.pos) e.pos e.b0 e.b1 { s with events := rest }
          rw [hs2] at hF2
          have hzm2 := zeroTicks_mono hF2.1
          have hnz2 : zeroTicks s2 = zeroTicks { s with events := rest } := by omega
          have hoosE : (triggerEvent k (s.get e.pos) e.pos e.b0 e.b1 |>.run { s with events := rest }).2.oos = none := by
            rw [hs2]; exact hoos2'
          have hev1 := hEv k (s.get e.pos) e.pos e.b0 e.b1 { s with events := rest } rfl hI' hsf hh hoos hoosE
            (by rw [hs2]; exact hnz2)
          rw [hs2] at hev1
          obtain ⟨M, hMok, hAc, hRe⟩ := hev1
          have hprem : ∀ sticky dir e', s.get e.pos = BS.piston sticky dir e' →
              Fresh { s with events := rest } dir s2 → dir.axis = d.axis := by
            intro sticky dir e' _ hfr
            obtain ⟨id, hge, be, hbe, hsrc, hdir⟩ := hfr
            exact axis_event hAx hRBF hge hbe hsrc hdir
          refine ⟨?_, ?_, ?_, frame_trans hF1 hF2, by omega, M, hMok, ?_, fun L hcv hcnt => hRe L hcv hcnt hprem, ?_⟩
          · have := (⟨trigger_inv''_of mvEvent k (s.get e.pos) e.pos e.b0 e.b1 { s with events := rest } hI'.1 hoosE,
              lowEvent' k (s.get e.pos) e.pos e.b0 e.b1 { s with events := rest } hI'.2 hoosE⟩ : Inv3' _)
            rw [hs2] at this; exact this
          · have := hSl k (s.get e.pos) e.pos e.b0 e.b1 { s with events := rest } rfl hI' hsf hbe hh hoos hoosE
            rw [hs2] at this; exact this
          · have := hand_ev k (s.get e.pos) e.pos e.b0 e.b1 { s with events := rest }
            rw [hs2] at this; rw [this]; exact hh
          · intro kk hk
            have hA1 : AcqK kk 0 0 s { s with events := rest } :=
              Qs.acqK0 kk (Qs.of_same (a := s) (b := { s with events := rest }) rfl rfl rfl)
            have := AcqK.comp hA1 ((AcqK_iff kk _ _ _ _).1 (hAc kk hk)) hF1 hF2
            simpa using this
          · have := (hB.1 k (s.get e.pos) e.pos e.b0 e.b1 { s with events := rest }).1
            rw [hs2] at this; exact this
        · rw [if_neg hc] at hs2
          subst hs2
          refine ⟨hI', ⟨hsf, hbe⟩, hh, hF1, hz1, [], movesOK_nil, fun kk _ => ?_, fun L _ _ => ?_, Nat.le_refl _⟩
          · simpa [sumK_nil] using (Qs.acqK0 kk (Qs.of_same (a := s) (b := { s with events := rest }) rfl rfl rfl))
          · simp only [ones, List.filter_nil, List.length_nil]
            have : rearSum L ({ s with events := rest } : St).view d = rearSum L s.view d := rfl
            omega
      obtain ⟨hi2, hsf2, hh2, hF12, hz2, M1, hM1, hA1, hR1, hsz⟩ := main
      have hAx2 : AxisStep d.axis s2 (ph2 k s2) := axis_suf hAx hsz
      obtain ⟨M2, hM2, hA2, hR2⟩ := ih s2 hi2 hsf2.1 hsf2.2 hh2 hoos2' hoos2 (by unfold NZ; omega) hAx2
      refine ⟨M1 ++ M2, fun m hm => (List.mem_append.1 hm).elim (hM1 m) (hM2 m), fun kk hk => (AcqK_iff kk _ _ _ _).2 ?_, ?_⟩
      · have := AcqK.comp (hA1 kk hk) ((AcqK_iff kk _ _ _ _).1 (hA2 kk hk)) hF12 hFin
        have e1 : sumK kk (M1 ++ M2) = sumK kk M1 + sumK kk M2 := by simp [sumK, List.map_append, List.sum_append]
        have e3 : 3 * (sumK kk M1 + M1.length) + 3 * (sumK kk M2 + M2.length) =
            3 * (sumK kk (M1 ++ M2) + (M1 ++ M2).length) := by rw [e1, List.length_append]; omega
        rw [e3] at this
        rw [e1]; simpa [e1] using this
      · have c1 : ∀ L, Cov L s s2 → cnt L s2.view ≤ cnt L s.view := fun L hcv => by
          have := (hA1 allT ⟨rfl, rfl⟩ ⟨0, 0, 0⟩ L ⟨by decide, by decide, by decide⟩ hcv).1
          rwa [cntK_all, cntK_all] at this
        have c2 := cnt_of_acct (hA2 allT ⟨rfl, rfl⟩)
        have := rear_comp (d := d) hF12 hFin c1 c2 hR1 hR2
        rw [ones_append']
        push_cast
        exact this

theorem p2R_of (hS : SlimeEv) (hB : BEFixEv) : P2R := by
  intro n s d hinv hh hoos hoos2 hnz hsf hbe hax
  obtain ⟨M, hM, hA, hR⟩ := p2R_loop d (evFactRP d) hS hB n s hinv hsf hbe hh hoos hoos2 hnz hax
  exact ⟨M, hM, fun k h1 h2 => hA k ⟨h1, h2⟩, hR⟩

end UM.Speed

#print axioms UM.Speed.p2R_of
