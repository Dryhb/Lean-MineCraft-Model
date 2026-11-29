/-
  UM.GeomSides : pistons facing +-y / +-z (any facing /= +x) in the "all block moves are +x" class.

  A piston facing +-y or +-z can neither push nor pull a block along +x, so in this class its act
  moves no block (`pushed = []`) and carries no F2 obligation.  `GeomTraceS` = GeomTrace where each act
  has a facing; non-+x acts push nothing, and the +x acts satisfy all GeomTrace axioms.  `side_bound`
  restricts to the sub-trace of +x acts (a GeomTrace) and applies `geom_bound_final`: 59|v| <= 18T.

  NOT covered: -x facing.  A sticky -x piston pulls the block in front of it (at -x of the piston)
  toward the piston, i.e. +x, on retraction; that is a +x block move caused by a non-+x act, which
  contradicts "non-+x acts push nothing".  (A sticky -x piston's retraction pull moves a block +x.)
  So -x acts cannot be assumed to move nothing, and are excluded from this reduction.
-/
import UM.GeomFinal

namespace UM.Myren

inductive Face | px | nx | py | ny | pz | nz deriving DecidableEq

structure GeomTraceS extends PistonTrace where
  stepX : ∀ (b : Fin C) (t : Nat), pos b (t + 1) = pos b t ∨ pos b (t + 1) = (pos b t).add ex
  inj : ∀ (t : Nat) (b b' : Fin C), pos b t = pos b' t → b = b'
  facing : Act C → Face
  noPush : ∀ a ∈ acts, facing a ≠ Face.px → a.pushed = []
  pushMove : ∀ a ∈ acts, ∀ b : Fin C, a.pushed.contains b = true → pos b (a.time + 1) = (pos b a.time).add ex
  retr : Act C → Nat
  retr_ge : ∀ a ∈ acts, facing a = Face.px → a.time ≤ retr a
  F1 : ∀ a ∈ acts, facing a = Face.px → ∀ s, a.time ≤ s → s ≤ retr a + 2 → pos a.pusher (s + 1) = pos a.pusher s
  disj : acts.Pairwise (fun a a' => facing a = Face.px → facing a' = Face.px → a.pusher = a'.pusher →
    retr a < a'.time ∨ retr a' < a.time)
  att : Act C → Bool
  bnd : Nat
  attBnd : (acts.filter (fun a => decide (facing a = Face.px) && !att a)).length ≤ bnd
  cutter : Act C → Fin C
  offs : Act C → V3
  cutT : Act C → Nat
  F2 : ∀ a ∈ acts, facing a = Face.px → att a = true →
    isPiston (cutter a) = false ∧ offs a ∈ N0 ∧ a.time ≤ cutT a ∧ cutT a ≤ retr a ∧
    pos (cutter a) (cutT a) = (pos a.pusher (cutT a)).add (offs a) ∧
    pos (cutter a) (cutT a + 1) = (pos (cutter a) (cutT a)).add ex

namespace GeomTraceS
variable (S : GeomTraceS)

def Rb {C : Nat} (a a' : Act C) : Prop :=
  ∀ b : Fin C, a.involves b = true → a'.involves b = true → a.time + 3 ≤ a'.time ∨ a'.time + 3 ≤ a.time

theorem busy_pw {C : Nat} (l : List (Act C))
    (h : ∀ (i j : Fin l.length) (b : Fin C), i ≠ j →
      l[i].involves b = true → l[j].involves b = true →
      l[i].time + 3 ≤ l[j].time ∨ l[j].time + 3 ≤ l[i].time) : l.Pairwise Rb := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  unfold Rb
  intro b h1 h2
  exact h ⟨i, hi⟩ ⟨j, hj⟩ b (fun e => by have := congrArg Fin.val e; simp at this; omega) h1 h2

theorem pw_busy {C : Nat} (l : List (Act C)) (h : l.Pairwise Rb) :
    ∀ (i j : Fin l.length) (b : Fin C), i ≠ j →
      l[i].involves b = true → l[j].involves b = true →
      l[i].time + 3 ≤ l[j].time ∨ l[j].time + 3 ≤ l[i].time := by
  rw [List.pairwise_iff_getElem] at h
  intro i j b hne h1 h2
  rcases Nat.lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with hl | hl
  · exact h i j i.2 j.2 hl b h1 h2
  · exact (h j i j.2 i.2 hl b h2 h1).symm

/-- The sub-trace of +x-facing acts. -/
def sub : GeomTrace where
  C := S.C
  pos := S.pos
  acts := S.acts.filter (fun a => decide (S.facing a = Face.px))
  limit a ha := S.limit a ((List.mem_filter.1 ha).1)
  move b t := by
    have h := S.move b t
    have e : (S.acts.filter (fun a => a.time == t && a.pushed.contains b)).length =
        ((S.acts.filter (fun a => decide (S.facing a = Face.px))).filter
          (fun a => a.time == t && a.pushed.contains b)).length := by
      rw [List.filter_filter]
      congr 1
      apply List.filter_congr
      intro a ha
      by_cases hf : S.facing a = Face.px
      · simp [hf]
      · simp [S.noPush a ha hf]
    exact e ▸ h
  busy := by
    apply pw_busy
    exact (busy_pw S.acts S.busy).sublist (List.filter_sublist)
  isPiston := S.isPiston
  pusherPiston a ha := S.pusherPiston a ((List.mem_filter.1 ha).1)
  stepX := S.stepX
  pushMove a ha := S.pushMove a ((List.mem_filter.1 ha).1)
  inj := S.inj
  retr := S.retr
  retr_ge a ha := S.retr_ge a ((List.mem_filter.1 ha).1) (by simpa using (List.mem_filter.1 ha).2)
  F1 a ha := S.F1 a ((List.mem_filter.1 ha).1) (by simpa using (List.mem_filter.1 ha).2)
  disj := by
    have := S.disj.sublist (List.filter_sublist (p := fun a => decide (S.facing a = Face.px)))
    have h2 := List.Pairwise.filter (p := fun a => decide (S.facing a = Face.px)) (R := fun a a' => S.facing a = Face.px → S.facing a' = Face.px → a.pusher = a'.pusher → S.retr a < a'.time ∨ S.retr a' < a.time) S.disj
    refine List.Pairwise.imp_of_mem ?_ h2
    intro a a' ha ha' h
    exact h (by simpa using (List.mem_filter.1 ha).2) (by simpa using (List.mem_filter.1 ha').2)
  att := S.att
  bnd := S.bnd
  attBnd := by
    have := S.attBnd
    simp only [List.filter_filter]
    simpa [Bool.and_comm] using this
  cutter := S.cutter
  offs := S.offs
  cutT := S.cutT
  F2 a ha := S.F2 a ((List.mem_filter.1 ha).1) (by simpa using (List.mem_filter.1 ha).2)

end GeomTraceS

theorem side_bound (F : Nat → GeomTraceS) (T : Nat) (v : V3) (c n β : Nat) (hc : 0 < c)
    (hF : ∀ K, (F K).C = c ∧ (F K).nP = n ∧ (F K).bnd = β ∧ (F K).toPushTrace.PeriodicUpTo K T v) :
    59 * v.norm1 ≤ 18 * T :=
  geom_bound_final (fun K => (F K).sub) T v c n β hc hF

end UM.Myren
