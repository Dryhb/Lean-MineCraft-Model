/-
  UM.Speed.Spec : the lemma interfaces of the proof (each proved in its own file, see README_SPEED.md).
  serverTick = pre ; block ticks (ph1) ; block events (ph2) ; mid ; block entities (ph3).
-/
import UM.Speed.Defs

namespace UM.Speed
open UM

def pre (s : St) : St := { s with handling := true, gameTime := s.gameTime + 1 }
def mid (s : St) : St := { s with handling := false }
def ph1 (n : Nat) (s : St) : St := ((blockTicksPhase n).run s).2
def ph2 (n : Nat) (s : St) : St := ((runBlockEvents n).run s).2
def ph3 (n : Nat) (s : St) : St := ((tickBlockEntities n).run s).2

/-- [Frame] the three phases only change logged cells and never clear `oos`. -/
def FrameSpec : Prop :=
  (∀ n s, Frame s (ph1 n s)) ∧ (∀ n s, Frame s (ph2 n s)) ∧ (∀ n s, Frame s (ph3 n s))

/-- [Inv] the invariant survives each phase (when the tick stays in scope). -/
def InvSpec : Prop :=
  (∀ n s, Inv s → s.handling = true → (ph1 n s).oos = none → Inv (ph1 n s)) ∧
  (∀ n s, Inv s → s.handling = true → (ph2 n s).oos = none → Inv (ph2 n s)) ∧
  (∀ n s, Inv s → s.handling = false → (ph3 n s).oos = none → Inv (ph3 n s))

/-- [P1] block ticks (observers, lamps + update cascades) move nothing and lower no weight. -/
def P1Spec : Prop :=
  ∀ n s, Inv s → s.handling = true → s.oos = none → (ph1 n s).oos = none → NZ s (ph1 n s) →
    Acct 0 0 0 s (ph1 n s)

/-- [P2] block events: S pushed blocks in P non-empty moves, push limit, +3 weight per participant. -/
def P2Spec : Prop :=
  ∀ n s, Inv s → s.handling = true → s.oos = none → (ph2 n s).oos = none → NZ s (ph2 n s) →
    ∃ S P, S ≤ 12 * P ∧ Acct S P 0 s (ph2 n s)

/-- [P3] block entities: every weight drops by at most one, nothing moves. -/
def P3Spec : Prop :=
  ∀ n s, Inv s → s.handling = false → s.oos = none → (ph3 n s).oos = none → NZ s (ph3 n s) →
    Acct 0 0 1 s (ph3 n s)

end UM.Speed
