/-
  UM.MyrenTick : the arithmetic core of Myren's argument in the identity-free form used by the
  engine bridge (see ../PLAN_NZT.md). Over ONE period of T ticks:
    C  = number of "real" blocks (non-air, not piston heads; a moving cell counts as the block it carries),
    D  = |v|_1,  S = blocks pushed (sum over push actions),  P = push actions,
    Ev = per-tick count of blocks pushed or pushing, summed,   Es = per-snapshot count of blocks that are
         moving or extended pistons, summed (cyclically, using the periodic end state).
  Bridge facts (to be proved from the engine): budget, units, events, limit, displacement.
-/
namespace UM.MyrenTick

theorem bound (C T D S P Ev Es : Nat) (hC : 0 < C)
    (budget : Ev + Es ≤ C * T)       -- each tick, engaged blocks are distinct real blocks
    (units : 2 * (S + P) ≤ Es)       -- pushed blocks and pushers stay engaged 2 more snapshots (no 0-tick)
    (events : S + P ≤ Ev)            -- each action engages its pushed blocks and its pusher at its tick
    (limit : S ≤ 12 * P)             -- push limit 12
    (disp : C * D ≤ S) :             -- sum of real-block displacements along a sign vector
    13 * D ≤ 4 * T := by
  have h1 : 3 * (S + P) ≤ C * T := by omega
  have h2 : 39 * S ≤ 12 * (C * T) := by omega
  have h3 : C * (39 * D) ≤ C * (12 * T) := by
    have : C * (39 * D) = 39 * (C * D) := by rw [Nat.mul_left_comm]
    have h4 : C * (12 * T) = 12 * (C * T) := by rw [Nat.mul_left_comm]
    omega
  have := Nat.le_of_mul_le_mul_left h3 hC
  omega

end UM.MyrenTick
