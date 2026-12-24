module

public import FiniteTopology
public import FiniteTopologyLSWeakDeletionHighTargetThreeMiddle
public import FiniteTopologyObstructionStructure
public import FiniteTopologyStructure

@[expose] public section

namespace FiniteTopology

open Set ObstructionStructure

universe u

/-- In the non-antichain case, two middle points lie below a third, with
a fourth that is either isolated inside the middle layer or is above
the same two points. All four vertices are specified. -/
structure FourMiddleFork (C : Type u) [PartialOrder C] where
  i : C
  k : C
  j : C
  l : C
  iMiddle : IsMiddle i
  kMiddle : IsMiddle k
  jMiddle : IsMiddle j
  lMiddle : IsMiddle l
  ik : i ≠ k
  ij : i ≠ j
  il : i ≠ l
  kj : k ≠ j
  kl : k ≠ l
  jl : j ≠ l
  allMiddle : ∀ {z : C}, IsMiddle z → z = i ∨ z = k ∨ z = j ∨ z = l
  strict : ∀ {u v : C}, IsMiddle u → IsMiddle v →
    (u < v ↔ (u = i ∨ u = k) ∧ (v = j ∨ (v = l ∧ i < l)))

theorem two_minima_four_middle_shape
    {C : Type u} [PartialOrder C] [Fintype C] (core : NoBeat C)
    (fewMinima : (minima C).card ≤ 2) (fewMiddle : (middle C).card ≤ 4) :
    (∀ {u v : C}, IsMiddle u → IsMiddle v → ¬ u < v) ∨ Nonempty (FourMiddleFork C) := by
  classical
  by_cases anti : ∀ {u v : C}, IsMiddle u → IsMiddle v → ¬ u < v
  · exact Or.inl anti
  push_neg at anti
  obtain ⟨i, j, im, jm, ij⟩ := anti
  have allBelow {p z : C} (pm : IsMin p) (nonmin : ¬ IsMin z) : p < z :=
    every_minimum_below_of_two_minima core fewMinima pm nonmin
  have competing {a b : C} (ab : a < b) : ∃ c : C, c < b ∧ ¬ c ≤ a := by
    by_contra! greatest
    exact (core b).2 ⟨a, ab, greatest⟩
  obtain ⟨k, kj, ki⟩ := competing ij
  have km : IsMiddle k := ⟨fun min => ki (allBelow min im.1).le, fun max => max.not_lt kj⟩
  obtain ⟨a, ja⟩ := not_isMax_iff.mp jm.2
  obtain ⟨l, la, lj⟩ := competing ja
  have lm : IsMiddle l := ⟨fun min => lj (allBelow min jm.1).le, fun max => max.not_lt la⟩
  have ikNe : i ≠ k := fun eq => ki eq.ge
  have ijNe : i ≠ j := ij.ne
  have ilNe : i ≠ l := fun eq => lj (eq ▸ ij.le)
  have kjNe : k ≠ j := kj.ne
  have klNe : k ≠ l := fun eq => lj (eq ▸ kj.le)
  have jlNe : j ≠ l := fun eq => lj eq.ge
  have allMiddle {z : C} (zm : IsMiddle z) : z = i ∨ z = k ∨ z = j ∨ z = l := by
    have sub : ({i, k, j, l} : Finset C) ⊆ middle C := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact mem_middle.mpr im
      · exact mem_middle.mpr km
      · exact mem_middle.mpr jm
      · exact mem_middle.mpr lm
    have four : ({i, k, j, l} : Finset C).card = 4 := by
      simp [Finset.card_insert_of_notMem, ikNe, ijNe, ilNe, kjNe, klNe, jlNe]
    have same := Finset.eq_of_subset_of_card_le sub (by omega)
    have inside := mem_middle.mpr zm
    rw [← same] at inside
    simpa only [Finset.mem_insert, Finset.mem_singleton] using inside
  have notIK : ¬ i < k := by
    intro ik
    obtain ⟨z, zk, zi⟩ := competing ik
    have zm : IsMiddle z := ⟨fun min => zi (allBelow min im.1).le, fun max => max.not_lt zk⟩
    rcases allMiddle zm with rfl | rfl | rfl | rfl
    · exact zi le_rfl
    · exact lt_irrefl _ zk
    · exact (asymm zk kj).elim
    · exact lj (zk.trans kj).le
  have notKI : ¬ k < i := fun lt => ki lt.le
  have notJI : ¬ j < i := asymm ij
  have notJK : ¬ j < k := asymm kj
  have notLI : ¬ l < i := fun lt => lj (lt.trans ij).le
  have notLK : ¬ l < k := fun lt => lj (lt.trans kj).le
  have notLJ : ¬ l < j := fun lt => lj lt.le
  have notJL : ¬ j < l := by
    intro jl
    obtain ⟨z, zl, zj⟩ := competing jl
    have zm : IsMiddle z := ⟨fun min => zj (allBelow min jm.1).le, fun max => max.not_lt zl⟩
    rcases allMiddle zm with rfl | rfl | rfl | rfl
    · exact zj ij.le
    · exact zj kj.le
    · exact zj le_rfl
    · exact lt_irrefl _ zl
  have both : i < l ↔ k < l := by
    constructor
    · intro il
      obtain ⟨z, zl, zi⟩ := competing il
      have zm : IsMiddle z := ⟨fun min => zi (allBelow min im.1).le, fun max => max.not_lt zl⟩
      rcases allMiddle zm with rfl | rfl | rfl | rfl
      · exact (zi le_rfl).elim
      · exact zl
      · exact (notJL zl).elim
      · exact (lt_irrefl _ zl).elim
    · intro kl
      obtain ⟨z, zl, zk⟩ := competing kl
      have zm : IsMiddle z := ⟨fun min => zk (allBelow min km.1).le, fun max => max.not_lt zl⟩
      rcases allMiddle zm with rfl | rfl | rfl | rfl
      · exact zl
      · exact (zk le_rfl).elim
      · exact (notJL zl).elim
      · exact (lt_irrefl _ zl).elim
  refine Or.inr ⟨⟨i, k, j, l, im, km, jm, lm, ikNe, ijNe, ilNe,
    kjNe, klNe, jlNe, @allMiddle, ?_⟩⟩
  intro x y xm ym
  rcases allMiddle xm with rfl | rfl | rfl | rfl <;>
  rcases allMiddle ym with rfl | rfl | rfl | rfl <;>
  simp [ikNe, ijNe, ilNe, kjNe, klNe, jlNe,
    Ne.symm ikNe, Ne.symm ijNe, Ne.symm ilNe, Ne.symm kjNe, Ne.symm klNe,
    Ne.symm jlNe, notIK, notKI, notJI, notJK, notLI, notLK, notLJ, notJL, ij, kj, ← both]

end FiniteTopology
