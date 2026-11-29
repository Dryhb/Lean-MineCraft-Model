/-
  UM.Speed.P2RGeo : view-level facts about the cascade-free shadow `mbCore` for the rear-sum accounting (P2R).
-/
import UM.Speed.P2KRet
import UM.Speed.P2RPush
import UM.Speed.RearLemmas

namespace UM.Speed
open UM

theorem real_pushed (t : St) (x : Pos) (h : Pushed (t.world x) = true) : t.view.real x = true := by
  rw [real_of_nonmoving t.view x (fun s f => Pushed_nm h s f)]
  show realBS (t.world x) = true
  generalize t.world x = b at h
  cases b <;> simp_all [Pushed, realBS]

theorem mem_ray {p : Pos} {dir : Dir} {k : Nat} {x : Pos} :
    x ∈ (List.range k).map (fun (i : Nat) => p.rel dir ((i : Int) + 1)) ↔
      ∃ i : Int, 1 ≤ i ∧ i ≤ k ∧ x = p.rel dir i := by
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨(j : Int) + 1, by omega, by omega, rfl⟩
  · rintro ⟨i, h1, h2, rfl⟩
    refine ⟨(i - 1).toNat, by omega, ?_⟩
    congr 1; omega

/-- the real set of the extension shadow with a non-empty push ray. -/
theorem shadow_ext_real {p : Pos} {dir : Dir} {sticky : Bool} {r : RSt} {s t' : St} {k : Nat}
    (hk : 1 ≤ k) (hT : r.toPush = (List.range k).map (fun (i : Nat) => p.rel dir ((i : Int) + 1)))
    (hnd : r.toPush.Nodup) (hpT : p ∉ r.toPush) (hP : ∀ q ∈ r.toPush, Pushed (s.get q) = true)
    (hok : BeOK s) (ht' : ((mbCore p dir sticky true r).run s).2 = t')
    (hres : ((mbCore p dir sticky true r).run s).1 = true) :
    ∀ q, t'.view.real q = true ↔
      ((s.view.real q = true ∧ ¬ ∃ i : Int, 1 ≤ i ∧ i ≤ k ∧ q = p.rel dir i) ∨
        ∃ i : Int, 1 ≤ i ∧ i ≤ k ∧ q = p.rel dir (i + 1)) := by
  obtain ⟨-, hWd, hBd, -, hWa, hBa, hWo, hBo⟩ := mbCore_spec p dir sticky true r s hok hnd hpT t' ht' hres
  simp only [ite_true] at hWd hBd hWo hBo
  have hmem : ∀ x, x ∈ r.toPush ↔ ∃ i : Int, 1 ≤ i ∧ i ≤ k ∧ x = p.rel dir i := by
    intro x; rw [hT]; exact mem_ray
  have hrelstep : ∀ i : Int, (p.rel dir i).rel dir = p.rel dir (i + 1) := fun i => rel_step p dir i
  intro q
  by_cases hd : ∃ i : Int, 1 ≤ i ∧ i ≤ k ∧ q = p.rel dir (i + 1)
  · obtain ⟨i, h1, h2, rfl⟩ := hd
    have hx : p.rel dir i ∈ r.toPush := (hmem _).2 ⟨i, h1, h2, rfl⟩
    have hw := hWd _ hx
    have hb := hBd _ hx
    rw [hrelstep] at hw hb
    have hr : t'.view.real (p.rel dir (i + 1)) = true := by
      have hp : Pushed (s.world (p.rel dir i)) = true := by simpa [St.get] using hP _ hx
      have hpush' : realBS (s.world (p.rel dir i)) = true := by
        generalize s.world (p.rel dir i) = b at hp
        cases b <;> simp_all [Pushed, realBS]
      unfold View.real
      simp only [St.view, hw, hb, Option.map_some, BE.v, newB, nbe']
      exact hpush'
    exact ⟨fun _ => Or.inr ⟨i, h1, h2, rfl⟩, fun _ => hr⟩
  · by_cases ha : q = p.rel dir 1
    · subst ha
      have hw := hWa rfl
      have hb := hBa rfl
      have hr : t'.view.real (p.rel dir 1) = false := by
        unfold View.real
        simp only [St.view, hw, hb, Option.map_some, BE.v, newB, nbe']
        rfl
      rw [hr]
      constructor
      · intro h; cases h
      · rintro (⟨-, h⟩ | ⟨i, h1, h2, h3⟩)
        · exact absurd ⟨1, by omega, by omega, rfl⟩ h
        · exact absurd ⟨i, h1, h2, h3⟩ hd
    · have hnT : q ∉ r.toPush := by
        intro hq
        obtain ⟨i, h1, h2, rfl⟩ := (hmem _).1 hq
        by_cases hi : i = 1
        · subst hi; exact ha rfl
        · exact hd ⟨i - 1, by omega, by omega, by congr 1; omega⟩
      have hdx : ∀ x ∈ r.toPush, x.rel dir ≠ q := by
        intro x hx hxq
        obtain ⟨i, h1, h2, rfl⟩ := (hmem _).1 hx
        rw [hrelstep] at hxq
        exact hd ⟨i, h1, h2, hxq.symm⟩
      have e1 := hWo q hnT hdx (fun _ => ha)
      have e2 := hBo q hdx (fun _ => ha)
      have hr : t'.view.real q = s.view.real q := by
        unfold View.real
        simp only [St.view, e1, e2]
      rw [hr]
      have hn : ¬ ∃ i : Int, 1 ≤ i ∧ i ≤ k ∧ q = p.rel dir i := fun h => hnT ((hmem _).2 h)
      constructor
      · intro h; exact Or.inl ⟨h, hn⟩
      · rintro (⟨h, -⟩ | h)
        · exact h
        · exact absurd h hd

/-- the real set of the extension shadow with an empty push: nothing becomes real. -/
theorem shadow_ext_real0 {p : Pos} {dir : Dir} {sticky : Bool} {r : RSt} {s t' : St}
    (hT : r.toPush = []) (hok : BeOK s) (ht' : ((mbCore p dir sticky true r).run s).2 = t')
    (hres : ((mbCore p dir sticky true r).run s).1 = true) :
    ∀ q, t'.view.real q = true → s.view.real q = true := by
  have hnd : r.toPush.Nodup := by rw [hT]; exact List.nodup_nil
  have hpT : p ∉ r.toPush := by rw [hT]; simp
  obtain ⟨-, -, -, -, hWa, hBa, hWo, hBo⟩ := mbCore_spec p dir sticky true r s hok hnd hpT t' ht' hres
  simp only [ite_true] at hWo hBo
  intro q hq
  by_cases ha : q = p.rel dir 1
  · subst ha
    have hw := hWa rfl
    have hb := hBa rfl
    unfold View.real at hq
    simp only [St.view, hw, hb, Option.map_some, BE.v, newB, nbe'] at hq
    cases hq
  · have e1 := hWo q (by rw [hT]; simp) (by intro x hx; rw [hT] at hx; simp at hx) (fun _ => ha)
    have e2 := hBo q (by intro x hx; rw [hT] at hx; simp at hx) (fun _ => ha)
    unfold View.real at hq ⊢
    simp only [St.view, e1, e2] at hq ⊢
    exact hq

end UM.Speed
