/-
  UM.GeomFinal : the +x speed bound 18/59 blocks/tick (6.1017 b/s) for geometric traces, UNCONDITIONAL
  (both per-row lemmas proved: UM.rowBoundSingle, UM.RowTriple.rowBoundTriple).
-/
import UM.RowSingle
import UM.RowTriple

namespace UM.Myren

theorem geom_bound_final (F : Nat → GeomTrace) (T : Nat) (v : V3) (c n β : Nat) (hc : 0 < c)
    (hF : ∀ K, (F K).C = c ∧ (F K).nP = n ∧ (F K).bnd = β ∧ (F K).toPushTrace.PeriodicUpTo K T v) :
    59 * v.norm1 ≤ 18 * T :=
  geom_bound rowBoundSingle rowBoundTriple F T v c n β hc hF

end UM.Myren
