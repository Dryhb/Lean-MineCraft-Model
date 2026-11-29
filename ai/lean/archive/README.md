Archived Lean files (not part of the build; moved 2026-11-27).
- myren_model/: abstract Myren-model proofs (PushTrace/PistonTrace families): density, power, beta/observer-only,
  source, power-loss, +x geometric (PassLemma/RowSingle/RowTriple/Geom*). They imported each other as UM.X;
  to rebuild, copy back into lean/UM/. UM/Myren.lean (V3, PushTrace) stays in the build (used by Flying).
- speed_superseded/: DensK*, Ports, Strict3 replaced by UM/Speed/DensK3J.lean and Strict3J.lean.
- misc/: Examples, HashTest, Bridge/Pres (first bridge attempt).
