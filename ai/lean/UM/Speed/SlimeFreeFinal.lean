/-
  UM.Speed.SlimeFreeFinal : the slime-free axis bound, assembled.
    slimeEv   : one event keeps the world and the heap slime-free (InvSlimeA).
    the heap conjunct of BEFixEv (bes grows, BE fields fixed) : InvSlimeB.rb_triggerEvent.
-/
import UM.Speed.P2RLoop
import UM.Speed.SlimeFreeB
import UM.Speed.InvSlimeA
import UM.Speed.InvSlimeB

namespace UM.Speed
open UM

theorem slimeEv : SlimeEv := fun k st p b0 b1 s _ _ hs hb _ _ _ =>
  let q := qs_of_view hs hb
  ⟨qs_view (slime_triggerEvent k st p b0 b1 s q), (slime_triggerEvent k st p b0 b1 s q).2⟩

/-- MAIN (slime-free axis bound): |v|₁ (13 C + 11 r) ≤ 4 C T. -/
theorem slimeFreeBound : SlimeFreeBound :=
  slimeFreeFrom (p2R_of slimeEv ⟨fun k st p b0 b1 s => rb_triggerEvent k st p b0 b1 s, trivial⟩)

end UM.Speed
#print axioms UM.Speed.slimeFreeBound
