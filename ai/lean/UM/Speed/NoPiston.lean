/-
  UM.Speed.NoPiston : a machine WITHOUT PISTONS does not move (no hypothesis) [P] `noPiston_static`.
  No piston in the world (and none carried by a live moving block): the block-event phase changes no cell and no
  block entity (only pistons act on events; note blocks only play; a moving block only cleans its own map entry),
  phases 1 and 3 never create a real cell (`Qs.real`, `Ph.real`) and never create a piston. So over the period
  real(s') ⊆ real(s); with real(s') = real(s) shifted by v, the finite set real(s) is shifted into itself, hence
  empty when v ≠ 0 (`fin_shift`), contradicting "≥ 1 real block".
-/
import UM.Speed.NonPiston

namespace UM.Speed
open UM

def NoPW (s : St) : Prop := ∀ p, pistonT (s.world p).btype = false
/-- no live moving block carries a piston. -/
def NoPC (s : St) : Prop := ∀ p b, s.beAt p = some b → pistonT b.moved.btype = false
def NoP (s : St) : Prop := NoPW s ∧ NoPC s

/-- the part of the state the phase-2 claim tracks. -/
def Same (a b : St) : Prop := b.world = a.world ∧ b.bes = a.bes ∧ ∀ p, b.beAt p = a.beAt p

theorem same_refl (a : St) : Same a a := ⟨rfl, rfl, fun _ => rfl⟩
theorem same_trans {a b c : St} (h : Same a b) (k : Same b c) : Same a c :=
  ⟨k.1.trans h.1, k.2.1.trans h.2.1, fun p => (k.2.2 p).trans (h.2.2 p)⟩

theorem same_oos (a : St) (r : String) : Same a ((setOos r).run a).2 := by
  unfold setOos; show Same a (if a.oos.isNone then _ else a)
  split
  · exact ⟨rfl, rfl, fun _ => rfl⟩
  · exact same_refl a

theorem np_rbe_cons (k : Nat) (a : St) (e : BEvent) (rest : List BEvent) (he : a.events = e :: rest) :
    ((runBlockEvents (k+1)).run a).2 = ((runBlockEvents k).run
      (if ((a.get e.pos).btype == e.type) = true then ((triggerEvent k (a.get e.pos) e.pos e.b0 e.b1).run { a with events := rest }).2
       else { a with events := rest })).2 := by
  rw [runBlockEvents.eq_2]
  simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, he]
  show ((if ((a.get e.pos).btype == e.type) = true then
              StateT.bind (discard (triggerEvent k (a.get e.pos) e.pos e.b0 e.b1)) fun __r => runBlockEvents k
            else runBlockEvents k) { a with events := rest }).snd = _
  split <;> rfl

theorem np_rbe_nil (k : Nat) (a : St) (he : a.events = []) : ((runBlockEvents (k+1)).run a).2 = a := by
  rw [runBlockEvents.eq_2]
  simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, he]
  rfl

theorem getBE_run (a : St) (p : Pos) : ((getBE p).run a).2 = (match a.beMap p with
    | none => a
    | some id => if a.bes[id]!.removed = true then { a with beMap := updFun a.beMap p none } else a) := by
  unfold getBE
  simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure]
  cases h : a.beMap p with
  | none => simp only [h]; rfl
  | some id =>
    simp only [h]
    by_cases hr : a.bes[id]!.removed = true
    · simp only [hr, ite_true]; rfl
    · simp only [hr, ite_false, Bool.false_eq_true]; rfl

theorem same_getBE (a : St) (p : Pos) : Same a ((getBE p).run a).2 := by
  rw [getBE_run]
  cases hid : a.beMap p with
  | none => exact same_refl a
  | some id =>
    simp only
    by_cases hr : a.bes[id]!.removed = true
    · simp only [hr, ite_true]
      refine ⟨rfl, rfl, fun q => ?_⟩
      by_cases hq : q = p
      · subst hq; simp [St.beAt, updFun, hid, hr]
      · simp [St.beAt, updFun, hq]
    · simp only [hr, ite_false, Bool.false_eq_true]; exact same_refl a

/-- a block event on a non-piston block changes nothing tracked. -/
theorem same_trigger (k : Nat) (st : BS) (p : Pos) (b0 b1 : Nat) (a : St) (hst : pistonT st.btype = false) :
    Same a ((triggerEvent k st p b0 b1).run a).2 := by
  cases k with
  | zero => exact same_oos a "fuel"
  | succ k =>
    cases st with
    | piston sk f e => cases sk <;> simp [pistonT, BS.btype] at hst
    | moving sk f => exact same_getBE a p
    | _ => exact same_refl a

/-- PHASE 2 without pistons in the world: world, heap and live block entities unchanged. -/
theorem same_rbe : ∀ n (a : St), NoPW a → Same a ((runBlockEvents n).run a).2 := by
  intro n
  induction n with
  | zero => intro a _; exact same_oos a "fuel"
  | succ k ih =>
    intro a hp
    cases he : a.events with
    | nil => rw [np_rbe_nil k a he]; exact same_refl a
    | cons e rest =>
      rw [np_rbe_cons k a e rest he]
      have s1 : Same a { a with events := rest } := same_refl a
      have hp1 : NoPW { a with events := rest } := hp
      split
      · have s2 := same_trigger k (a.get e.pos) e.pos e.b0 e.b1 { a with events := rest } (hp e.pos)
        have hp2 : NoPW ((triggerEvent k (a.get e.pos) e.pos e.b0 e.b1).run { a with events := rest }).2 :=
          fun q => by rw [s2.1]; exact hp1 q
        exact same_trans s1 (same_trans s2 (ih _ hp2))
      · exact same_trans s1 (ih _ hp1)

theorem view_of_same {a b : St} (h : Same a b) : b.view = a.view := by
  simp only [St.view, h.1]; congr 1; funext p; rw [h.2.2 p]

theorem cr_np {x y : BS} (h : CR x y) (hx : pistonT x.btype = false) : pistonT y.btype = false := by
  rcases h with rfl | ⟨he, -⟩ | ⟨-, rfl⟩
  · exact hx
  · rw [← he]; exact hx
  · rfl

theorem mv_np {x : BS} (h : x.isMoving = true) : pistonT x.btype = false := by
  cases x <;> simp_all [BS.isMoving, pistonT, BS.btype]

/-- ONE TICK without pistons [P]: stays piston-free, and no cell becomes real. -/
theorem np_tick (n : Nat) (s : St) (hw : WFI Inv3' s) (ho : ((serverTick n).run s).2.oos = none) (hnp : NoP s) :
    NoP ((serverTick n).run s).2 ∧ ∀ p, ((serverTick n).run s).2.view.real p = true → s.view.real p = true := by
  have hs' : ((serverTick n).run s).2 = ph3 n (mid (ph2 n (ph1 n (pre s)))) := rfl
  rw [hs'] at ho ⊢
  generalize ha : ph2 n (ph1 n (pre s)) = a at ho ⊢
  have f1 : Frame (pre s) (ph1 n (pre s)) := frameSpec.1 n _
  have f2 : Frame (ph1 n (pre s)) a := ha ▸ frameSpec.2.1 n _
  have f3 : Frame (mid a) (ph3 n (mid a)) := frameSpec.2.2 n _
  have o3 : (mid a).oos = none := oos_back f3 ho
  have o2 : a.oos = none := o3
  have o1 : (ph1 n (pre s)).oos = none := oos_back f2 o2
  have hI0 : Inv3' (pre s) := ⟨inv''_same hw.1.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hw.1.2⟩
  have hh1 : (ph1 n (pre s)).handling = true := by rw [handSpec.1]; rfl
  have hI1 : Inv3' (ph1 n (pre s)) := (invSpecI3' lowPhases hasLvPhases).1 n _ hI0 rfl o1
  have hI2 : Inv3' a := ha ▸ (invSpecI3' lowPhases hasLvPhases).2.1 n _ hI1 hh1 (ha ▸ o2)
  have hI3 : Inv3' (mid a) := ⟨inv''_same hI2.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl, hI2.2⟩
  -- phase 1
  have q1 : Qs (pre s) (ph1 n (pre s)) := blockTicksPhase_sq n (pre s) trivial
  have np1 : NoP (ph1 n (pre s)) :=
    ⟨fun p => cr_np (q1.2.2 p) (hnp.1 p), fun p b hb => hnp.2 p b (by rw [q1.2.1 p] at hb; exact hb)⟩
  -- phase 2
  have s2 : Same (ph1 n (pre s)) a := ha ▸ same_rbe n _ np1.1
  have np2 : NoP (mid a) :=
    ⟨fun p => by show pistonT (a.world p).btype = false; rw [s2.1]; exact np1.1 p,
     fun p b hb => np1.2 p b (by rw [← s2.2.2 p]; exact hb)⟩
  -- phase 3
  have hP := UM.Facts5.ph3_Ph n (mid a) hI3.1.toInv hI3.1.toInv.movedOK ho
  refine ⟨⟨fun p => ?_, fun p b hb => ?_⟩, fun p hp => ?_⟩
  · by_cases hm : ((mid a).world p).isMoving = true
    · rcases hP.c3 p hm with h | ⟨id, hmap, hlive, -, hcr, -⟩
      · rw [h]; exact mv_np hm
      · have hbe : (mid a).beAt p = some ((mid a).bes[id]!) := by simp [St.beAt, hmap, hlive]
        exact cr_np hcr (np2.2 p _ hbe)
    · exact cr_np (hP.c2 p (by simpa using hm)) (np2.1 p)
  · simp only [St.beAt] at hb
    split at hb
    · rename_i id hmap
      split at hb
      · cases hb
      · rename_i hlive
        simp only [Option.some.injEq] at hb; subst hb
        have hmap' : (mid a).beMap p = some id := by
          rcases hP.bm p with h | ⟨h, -⟩
          · rw [← h]; exact hmap
          · rw [h] at hmap; cases hmap
        have hid : id < (mid a).bes.size := hI3.1.toInv.mapSize p id hmap'
        have hf := hP.fld id hid
        have hl : ((mid a).bes[id]!).removed = false := by
          cases h : ((mid a).bes[id]!).removed
          · rfl
          · have := hf.2.2.2.2.2.2.2.1 h; simp_all
        have hbe : (mid a).beAt p = some ((mid a).bes[id]!) := by simp [St.beAt, hmap', hl]
        rw [hf.2.1]; exact np2.2 p _ hbe
    · cases hb
  · have h3 := hP.real hp
    have h2 : (ph1 n (pre s)).view.real p = true := by
      rw [← view_of_same s2]; exact h3
    exact Qs.real q1 h2

/-- NO-PISTON MACHINES ARE STATIC [P] (no hypothesis): a valid machine with no piston (none in the world, none
    carried by a live moving block) does not move. -/
theorem noPiston_static (s : St) (T : Nat) (v : Vec) (hv : ValidFMI Inv3' s T v) (hnp : NoP s) : v.norm1 = 0 := by
  obtain ⟨hw, _, ⟨L, hL⟩, ⟨p0, hp0⟩, s', hr, hobs⟩ := hv
  apply Classical.byContradiction; intro hv0
  -- along the run: stays piston-free, real cells only disappear
  have chain : ∀ (T : Nat) {a b : St}, WFI Inv3' a → NoP a → ReachNZT T a b →
      ∀ p, b.view.real p = true → a.view.real p = true := by
    intro T
    induction T with
    | zero => intro a b _ _ h; have : b = a := h; subst this; exact fun _ h => h
    | succ k ih =>
      intro a b hwa hna ⟨m, hs, hrm⟩
      obtain ⟨⟨_, n, hrun, hmo⟩, _⟩ := hs
      have hwm : WFI Inv3' m := by rw [← hrun]; exact UM.Facts5.wfi_tick n a hwa (by rw [hrun]; exact hmo)
      obtain ⟨hnm, hrm'⟩ := np_tick n a hwa (by rw [hrun]; exact hmo) hna
      rw [hrun] at hnm hrm'
      exact fun p hp => hrm' p (ih hwm hnm hrm p hp)
  have hsub := chain T hw hnp hr
  have hsh := shv_of_obs hobs
  have := fin_shift (fun q => s.view.real q = true) v hv0 L
    (fun q hq => by
      have e := real_shiftV hsh (q.shift v)
      rw [unshift_shiftP] at e
      exact hsub _ (by rw [e]; exact hq))
    (fun q hq => hL q (real_nonair _ _ hq)) p0
  exact this hp0

end UM.Speed
#print axioms UM.Speed.noPiston_static
