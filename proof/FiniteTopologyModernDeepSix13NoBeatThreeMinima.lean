module

public import FiniteTopologyModernDeepSix13NoBeatCrossChart
import all FiniteTopologyR139MinimalTwoMiddleCategoryFloorShared
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.R139TwoMiddle

open Topology ObstructionStructure Set

variable {P : Type*} [PartialOrder P] [Fintype P] {x : P}

/-- With three minimal points, a private maximum above the left middle
contains every minimum. Exactly one of them avoids the left middle. -/
theorem private_tip_covers_three_minima (L : TwoMiddleUpperLink x)
    (clean : NoBeat P) (three : (minima P).card = 3)
    {a : P} (left : L.left < a) (notRight : ¬ L.right ≤ a) :
    (∀ z : P, IsMin z → z ≤ a) ∧ ∃ v : P, IsMin v ∧ ¬ v ≤ L.left := by
  classical
  have xMin : IsMin x := by
    by_contra notMin
    have notMax : ¬ IsMax x := fun h => h.not_lt L.x_lt_left
    rcases L.middle_cases x ⟨notMin,notMax⟩ with h | h
    · exact L.x_lt_left.ne h
    · exact L.x_lt_right.ne h
  have belowLeft (z : P) (lt : z < L.left) : IsMin z := by
    by_contra notMin
    rcases L.middle_cases z ⟨notMin,fun h => h.not_lt lt⟩ with h | h
    · exact lt.ne h
    · exact L.off_right (h ▸ lt.le)
  have notBelow (m a : P) (lt : m < a) : ∃ v : P, v < a ∧ ¬ v ≤ m := by
    by_contra! allBelow
    exact (clean a).2 ⟨m,lt,allBelow⟩
  obtain ⟨u,lu,noUX⟩ := notBelow x L.left L.x_lt_left
  obtain ⟨v,va,noVL⟩ := notBelow L.left a left
  have uMin := belowLeft u lu
  have vMin : IsMin v := by
    by_contra notMin
    rcases L.middle_cases v ⟨notMin,fun h => h.not_lt va⟩ with h | h
    · exact noVL h.le
    · exact notRight (h ▸ va.le)
  have vNotX : v ≠ x := fun h => noVL (h.symm ▸ L.x_lt_left.le)
  have vNotU : v ≠ u := fun h => noVL (h.symm ▸ lu.le)
  have uNotX : u ≠ x := fun h => noUX h.le
  let threePoints : Finset P := {x,u,v}
  have subset : threePoints ⊆ minima P := by
    intro y present
    simp only [threePoints, Finset.mem_insert, Finset.mem_singleton] at present
    rcases present with h | h | h
    · exact h.symm ▸ mem_minima.mpr xMin
    · exact h.symm ▸ mem_minima.mpr uMin
    · exact h.symm ▸ mem_minima.mpr vMin
  have size : threePoints.card = 3 := by
    simp [threePoints,uNotX.symm,vNotX.symm,vNotU.symm]
  have all : threePoints = minima P :=
    Finset.eq_of_subset_of_card_le subset (by rw [size,three])
  refine ⟨?_,v,vMin,noVL⟩
  intro z minimal
  have present := mem_minima.mpr minimal
  rw [← all] at present
  simp only [threePoints, Finset.mem_insert, Finset.mem_singleton] at present
  rcases present with h | h | h
  · exact h.symm ▸ L.x_lt_left.le.trans left.le
  · exact h.symm ▸ lu.le.trans left.le
  · exact h.symm ▸ va.le

/-- Three minima prevent a single categorical target chart from meeting
both private tips and the common tip. -/
theorem no_shared_center_chart_of_three_minima (L : TwoMiddleUpperLink x)
    (clean : NoBeat P) (three : (minima P).card = 3)
    {a b : P} (aMax : IsMax a) (bMax : IsMax b)
    (left : L.left < a) (noR : ¬ L.right ≤ a)
    (right : L.right < b) (noL : ¬ L.left ≤ b)
    {C : Set (WithLowerSet {p : P // p ≠ x})} (cat : IsCategoricalOpen C)
    (aIn : WithLowerSet.toLowerSet (⟨a,maximal_survives_link_mark L aMax⟩ : {p : P // p ≠ x}) ∈ C)
    (bIn : WithLowerSet.toLowerSet (⟨b,maximal_survives_link_mark L bMax⟩ : {p : P // p ≠ x}) ∈ C)
    (centerIn : WithLowerSet.toLowerSet (⟨L.common,maximal_survives_link_mark L (shared_upper_is_maximal L)⟩ : {p : P // p ≠ x}) ∈ C) :
    False := by
  let K := TwoMiddleUpperLink.swapSides L
  obtain ⟨first,v,vMin,noVL⟩ := private_tip_covers_three_minima L clean three left noR
  have second := (private_tip_covers_three_minima K clean three right noL).1
  exact noVL (cross_overlap_below_left L aMax bMax left noR right cat aIn bIn centerIn
    v (first v vMin) (second v vMin))

#print axioms private_tip_covers_three_minima
#print axioms no_shared_center_chart_of_three_minima

end FiniteTopology.R139TwoMiddle
