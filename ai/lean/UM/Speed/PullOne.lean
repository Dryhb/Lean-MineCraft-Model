import UM.Speed.ShadowPlan
import UM.Speed.Resolve
namespace UM.Speed
open UM

theorem sticky_free {s : St} (h : SlimeFree s) (q : Pos) : (s.get q).isSticky = false := by
  have := h q; unfold St.get; cases hw : s.world q <;> simp_all [BS.isSticky]

theorem rl_nil (c : RCtx) (s : St) (k : Nat) : resolveLoop s c (k + 1) {} 0 = some (true, {}) := by
  rw [resolveLoop.eq_2]; rfl

theorem rl_one (c : RCtx) (s : St) (q : Pos) (hq : (s.get q).isSticky = false) :
    resolveLoop s c 64 { toPush := [q] } 0 = some (true, { toPush := [q] }) := by
  rw [show (64 : Nat) = 62 + 1 + 1 from rfl, resolveLoop.eq_2]
  simp only [List.getElem?_cons_zero, hq, Bool.false_eq_true, ite_false]
  rw [resolveLoop.eq_2]; rfl

theorem abl (s : St) (p : Pos) (dir : Dir) (hsf : SlimeFree s) (hair : (s.get (p.rel dir)).isAir = true) :
    addBlockLine s (RCtx.mk' p dir false) 4096 {} (p.rel dir 2) dir.opp = some (true, {}) ∨
    addBlockLine s (RCtx.mk' p dir false) 4096 {} (p.rel dir 2) dir.opp = some (true, { toPush := [p.rel dir 2] }) := by
  have hne : (p.rel dir 2).rel dir.opp (1 : Int) = p.rel dir := by
    cases dir <;> simp [Pos.rel, Dir.step, Dir.opp] <;> omega
  have hz : (p.rel dir 2).rel dir.opp.opp ((0 : Nat) : Int) = p.rel dir 2 := by
    cases dir <;> simp [Pos.rel, Dir.step, Dir.opp]
  have hne2 : (p.rel dir == p.rel dir 2) = false := by cases dir <;> simp [Pos.rel, Dir.step]
  have hpp : (p.rel dir 2 == p) = false := by
    cases dir <;> simp [Pos.rel, Dir.step] <;> intro h <;> cases p <;> simp_all [Pos.mk.injEq] <;> omega
  have hst := sticky_free hsf (p.rel dir 2)
  rw [show (4096 : Nat) = 4095 + 1 from rfl, addBlockLine.eq_2]
  simp only [RCtx.mk', Bool.false_eq_true, ite_false]
  by_cases hA : (s.get (p.rel dir 2)).isAir = true
  · left; simp [hA]
  by_cases hP : (!s.isPushable (s.get (p.rel dir 2)) (p.rel dir 2) dir.opp false dir.opp) = true
  · left; simp [hA, hP]
  right
  simp only [hA, hP, hpp, Bool.false_eq_true, ite_false, List.contains_nil, List.length_nil]
  rw [show (16 : Nat) = 15 + 1 from rfl, stickyChain.eq_2]
  simp only [hst, Bool.not_false, ite_true, show ¬ (1 + 0 > 12) by omega, ite_false]
  rw [show (4095 : Nat) = 4094 + 1 from rfl, forward.eq_2]
  simp only [List.range_one, List.reverse_singleton, List.map_cons, List.map_nil, List.nil_append, hz]
  have hne' : (p.rel dir 2).rel dir.opp ((1 : Nat) : Int) = p.rel dir := hne
  have hne3 : (p.rel dir 2 == p.rel dir) = false := by cases dir <;> simp [Pos.rel, Dir.step]
  rw [hne']
  simp [idxOf, List.findIdx?, List.findIdx?.go, hne3, hair]

theorem pullOne : PullOne := by
  intro s p dir r hsf hair h
  have hst := sticky_free hsf (p.rel dir 2)
  unfold resolve at h
  simp only [RCtx.mk', Bool.false_eq_true, ite_false, Bool.false_and] at h
  rw [show resolverFuel = 4096 from rfl] at h
  split at h
  · simp at h
  · rcases abl s p dir hsf hair with e | e <;> simp only [RCtx.mk', Bool.false_eq_true, ite_false] at e <;>
      simp only [e] at h
    · rw [show (64 : Nat) = 63 + 1 from rfl, rl_nil] at h; cases h; left; rfl
    · rw [rl_one _ _ _ hst] at h; cases h; right; rfl
end UM.Speed
#print axioms UM.Speed.pullOne
