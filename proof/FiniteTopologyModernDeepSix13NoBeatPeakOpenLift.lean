module

public import FiniteTopologyModernDeepSix13NoBeatCrossChart
import all FiniteTopologyR139MinimalTwoMiddleCategoryFloorShared
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.R139TwoMiddle

open Topology ObstructionStructure Set

variable {P : Type*} [PartialOrder P] [Fintype P] {x : P}

abbrev survivorChartTips (L : TwoMiddleUpperLink x)
    (C : Set (WithLowerSet {q : P // q ≠ x})) : Set P :=
  {p | ∃ top : IsMax p, WithLowerSet.toLowerSet (⟨p,maximal_survives_link_mark L top⟩ : {q : P // q ≠ x}) ∈ C}

abbrev peaksOpen (selected : Set P) : Set (WithLowerSet P) :=
  {z | ∃ tip ∈ selected, z.ofLowerSet ≤ tip}

/-- A family of retained peaks lying in one target chart lifts together to
a source chart when its peaks above the right middle can only be the
shared maximum. Move the mark left and fold the right cone up to its peak. -/
theorem source_open_of_one_side_and_center (L : TwoMiddleUpperLink x)
    {C : Set (WithLowerSet {q : P // q ≠ x})} (cat : IsCategoricalOpen C)
    {T : Set P} (listed : T ⊆ survivorChartTips L C)
    (rightOnlyCenter : ∀ p ∈ T, L.right ≤ p → p = L.common) : IsCategoricalOpen (peaksOpen T) := by
  classical
  let Q := {p : P // p ≠ x}
  let U := peaksOpen T
  have low : IsLowerSet U := by
    intro u v le
    rintro ⟨m,mT,um⟩
    exact ⟨m,mT,(show v.ofLowerSet ≤ u.ofLowerSet from le).trans um⟩
  have centerOn {z : U} (high : L.right ≤ z.val.ofLowerSet) : z.val.ofLowerSet ≤ L.common := by
    obtain ⟨m,mt,zm⟩ := z.property
    exact rightOnlyCenter m mt (high.trans zm) ▸ zm
  let f (p : P) : P := if p = x then L.left else if L.right ≤ p then L.common else p
  have away (p : P) : f p ≠ x := by
    by_cases eq : p = x
    · simpa only [f, if_pos eq] using L.x_lt_left.ne'
    · by_cases high : L.right ≤ p
      · simpa only [f, if_neg eq, if_pos high] using maximal_survives_link_mark L (shared_upper_is_maximal L)
      · simpa only [f, if_neg eq, if_neg high] using eq
  let move : U →o Q := ⟨fun z => ⟨f z.val.ofLowerSet,away z.val.ofLowerSet⟩, by
    intro u v le
    have uv : u.val.ofLowerSet ≤ v.val.ofLowerSet := le
    change f u.val.ofLowerSet ≤ f v.val.ofLowerSet
    by_cases vx : v.val.ofLowerSet = x
    · by_cases ux : u.val.ofLowerSet = x
      · simp only [f, if_pos ux, if_pos vx, le_refl]
      · have noRight : ¬ L.right ≤ u.val.ofLowerSet := fun h =>
          L.x_lt_right.not_ge (vx ▸ h.trans uv)
        simpa only [f, if_neg ux, if_neg noRight, if_pos vx] using
          (show u.val.ofLowerSet ≤ L.left from (vx ▸ uv).trans L.x_lt_left.le)
    · by_cases highV : L.right ≤ v.val.ofLowerSet
      · by_cases ux : u.val.ofLowerSet = x
        · simpa only [f, if_pos ux, if_neg vx, if_pos highV] using L.left_lt_common.le
        · by_cases highU : L.right ≤ u.val.ofLowerSet
          · simp only [f, if_neg ux, if_neg vx, if_pos highU, if_pos highV, le_refl]
          · simpa only [f, if_neg ux, if_neg highU, if_neg vx, if_pos highV] using
              uv.trans (centerOn highV)
      · have lowU : ¬ L.right ≤ u.val.ofLowerSet := fun h => highV (h.trans uv)
        by_cases ux : u.val.ofLowerSet = x
        · have above : x < v.val.ofLowerSet := lt_of_le_of_ne (ux ▸ uv) (Ne.symm vx)
          simpa only [f, if_pos ux, if_neg vx, if_neg highV] using (L.covers _ above).resolve_right highV
        · simpa only [f, if_neg ux, if_neg vx, if_neg lowU, if_neg highV] using uv⟩
  apply categorical_of_survivor_fold low cat move
  · intro z
    change z.val.ofLowerSet ≤ f z.val.ofLowerSet
    by_cases same : z.val.ofLowerSet = x
    · change z.val.ofLowerSet ≤ (if z.val.ofLowerSet = x then L.left else _)
      rw [if_pos same, same]
      exact L.x_lt_left.le
    · by_cases high : L.right ≤ z.val.ofLowerSet
      · simpa only [f, if_neg same, if_pos high] using centerOn high
      · simp only [f, if_neg same, if_neg high, le_refl]
  · intro z
    obtain ⟨m,mt,zm⟩ := z.property
    obtain ⟨top,member⟩ := listed mt
    by_cases same : z.val.ofLowerSet = x
    · have xm : x < m := lt_of_le_of_ne (same ▸ zm) (maximal_survives_link_mark L top).symm
      have lm : L.left ≤ m := by
        rcases L.covers m xm with left | right
        · exact left
        · rw [rightOnlyCenter m mt right]
          exact L.left_lt_common.le
      have inside := (IsLowerSet.isOpen_iff_isLowerSet.mp cat.1)
        (show (⟨L.left,L.x_lt_left.ne'⟩ : Q) ≤ ⟨m,maximal_survives_link_mark L top⟩ from lm) member
      have move_eq : move z = ⟨L.left,L.x_lt_left.ne'⟩ := Subtype.ext (if_pos same)
      exact move_eq.symm ▸ inside
    · by_cases high : L.right ≤ z.val.ofLowerSet
      · have eq := rightOnlyCenter m mt (high.trans zm)
        have move_eq : move z = ⟨m,maximal_survives_link_mark L top⟩ := by
          apply Subtype.ext
          change f z.val.ofLowerSet = m
          simp only [f, if_neg same, if_pos high, eq]
        exact move_eq.symm ▸ member
      · have below : move z ≤ (⟨m,maximal_survives_link_mark L top⟩ : Q) := by
          change f z.val.ofLowerSet ≤ m
          simpa only [f, if_neg same, if_neg high] using zm
        exact (IsLowerSet.isOpen_iff_isLowerSet.mp cat.1) below member

#print axioms source_open_of_one_side_and_center

end FiniteTopology.R139TwoMiddle
