/-
  UM.Speed.InvPresMv : `Inv'' = Inv' + movedOK`, conditional on the movedOK-preservation of the three phases
  (`MvPhases`), which is the only part not proved yet (moveBlocks' `moved` fields).
-/
import UM.Speed.InvPres

namespace UM.Speed
open UM

structure Inv'' (s : St) : Prop where
  base : Inv' s
  moved : mvOK s

theorem Inv''.toInv {s : St} (h : Inv'' s) : Inv s :=
  ⟨h.base.idle, h.base.ticking, h.base.pend, h.base.J.mapSize, h.base.mapLive, h.base.J.live,
    h.base.tickOnce, h.moved⟩

theorem inv''_of_ofList {s : St} (hb : s.bes = #[]) (hm : ∀ p, s.beMap p = none) (hw : s.wr = #[])
    (ht : ∀ p, s.tickerAt p = none) (htk : s.tickers = []) (hp : s.pendingT = [])
    (hu : s.upStack = [] ∧ s.upAdded = [] ∧ s.upCount = 0) (hk : s.tickingBE = false) : Inv'' s :=
  ⟨inv'_of_empty hb hm hw ht htk hp hu hk, fun id h => by rw [hb] at h; simp at h⟩

/-- the missing piece: `movedOK` survives the phases / one event (needs the moveBlocks shadow). -/
def MvPhases : Prop :=
  (∀ n s, mvOK s → mvOK (ph1 n s)) ∧ (∀ n s, mvOK s → (ph2 n s).oos = none → mvOK (ph2 n s)) ∧
  (∀ n s, mvOK s → mvOK (ph3 n s))

def MvEvent : Prop := ∀ k st p b0 b1 (s : St), mvOK s → ((triggerEvent k st p b0 b1).run s).2.oos = none →
  mvOK ((triggerEvent k st p b0 b1).run s).2

def InvSpecJM : Prop :=
  (∀ n s, Inv'' s → s.handling = true → (ph1 n s).oos = none → Inv'' (ph1 n s)) ∧
  (∀ n s, Inv'' s → s.handling = true → (ph2 n s).oos = none → Inv'' (ph2 n s)) ∧
  (∀ n s, Inv'' s → s.handling = false → (ph3 n s).oos = none → Inv'' (ph3 n s))

theorem invSpecJM_of (h : MvPhases) : InvSpecJM :=
  ⟨fun n s a _ ho => ⟨inv'_ph1 n s a.base ho, h.1 n s a.moved⟩,
   fun n s a _ ho => ⟨inv'_ph2 n s a.base ho, h.2.1 n s a.moved ho⟩,
   fun n s a _ ho => ⟨inv'_ph3 n s a.base ho, h.2.2 n s a.moved⟩⟩

theorem trigger_inv''_of (h : MvEvent) (k : Nat) (st : BS) (p : Pos) (b0 b1 : Nat) (s : St) (a : Inv'' s)
    (ho : ((triggerEvent k st p b0 b1).run s).2.oos = none) : Inv'' ((triggerEvent k st p b0 b1).run s).2 :=
  ⟨trigger_inv' k st p b0 b1 s a.base ho, h k st p b0 b1 s a.moved ho⟩

end UM.Speed
