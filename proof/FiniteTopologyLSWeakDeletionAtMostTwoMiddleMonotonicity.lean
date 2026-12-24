module

public import Batteries.Tactic.OpenPrivate
public import FiniteTopologyLSTwoMiddleCategoricalCriterion
public import FiniteTopologyLSWeakDeletionUniqueStrictIntermediates
public import FiniteTopologyLSWeakDeletionHighTargetRetractAddFive
import all FiniteTopologyLSWeakDeletionMiddleIncidentForest

@[expose] public section

namespace FiniteTopology

open Set Topology SimpleGraph ObstructionStructure
open private WeakDeletionOrderRetract.exposedCover_isBridge from FiniteTopologyLSWeakDeletionMiddleIncidentForest

universe u v

/-- For two incomparable middle points with both ambient bounds, the exact
chart criterion transfers every categorical source chart to the retract. -/
theorem WeakDeletionOrderRetract.hasCategoricalOpenCover_of_bounded_two_middle
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] [Finite C] (diagram : WeakDeletionOrderRetract x C)
    (weak : IsWeakPoint x) (base : C) (paths : ∀ z : C, (comparabilitySetoid C).r z base)
    (p q : C) (pq : ¬ p ≤ q) (qp : ¬ q ≤ p)
    (only : ∀ z : C, IsMiddle z → z = p ∨ z = q)
    (lowerBound : ∃ l : C, l ≤ p ∧ l ≤ q)
    (upperBound : ∃ u : C, p ≤ u ∧ q ≤ u)
    {k : Nat} (before : HasCategoricalOpenCover (WithLowerSet P) k) :
    HasCategoricalOpenCover (WithLowerSet C) k := by
  classical
  have distinct : p ≠ q := fun eq => pq eq.le
  have noTetra {a b c d : C} (ab : a < b) (bc : b < c) (cd : c < d) : False := by
    rcases only b ⟨ab.not_isMin, bc.not_isMax⟩ with bp | bq <;>
      rcases only c ⟨bc.not_isMin, cd.not_isMax⟩ with cp | cq
    · exact bc.ne (bp.trans cp.symm)
    · exact pq (by simpa only [bp, cq] using bc.le)
    · exact qp (by simpa only [bq, cp] using bc.le)
    · exact bc.ne (bq.trans cq.symm)
  apply diagram.hasCategoricalOpenCover_of_maxima_transfer ?_ before
  intro U categorical
  let S : Set C := {z | WithLowerSet.toLowerSet (diagram.toSource z) ∈ U}
  have lower : IsLowerSet S := fun a b ab hb =>
    (IsLowerSet.isOpen_iff_isLowerSet.mp categorical.1) (diagram.toSource.monotone ab) hb
  have forward {a b : S} (ab : a ⋖ b) (ap : a.val ≠ p) (aq : a.val ≠ q)
      (bp : b.val ≠ p) (bq : b.val ≠ q) : (hasse S).IsBridge s(a,b) := by
    have cov : a.val ⋖ b.val :=
      ⟨ab.lt, fun z az zb => @ab.2 ⟨z, lower zb.le b.property⟩ az zb⟩
    have minimal : IsMin a.val := Classical.byContradiction fun no =>
      (only a.val ⟨no, cov.lt.not_isMax⟩).elim ap aq
    have maximal : IsMax b.val := Classical.byContradiction fun no =>
      (only b.val ⟨cov.lt.not_isMin, no⟩).elim bp bq
    exact WeakDeletionOrderRetract.exposedCover_isBridge diagram weak categorical ab cov minimal maximal
  have restrictions : TwoMiddleChartConditions S p q := by
    constructor
    · intro a b edge ap aq bp bq
      rcases edge with ab | ba
      · exact forward ab ap aq bp bq
      · rw [Sym2.eq_swap]
        exact forward ba bp bq ap aq
    · intro _ _ _ _
      refine ⟨fun _ => upperBound, fun _ => lowerBound, ?_⟩
      rintro ⟨l, r, _, _, lr, lp, lq, rp, rq⟩ ⟨a, b, ha, hb, ab, pa, qa, pb, qb⟩
      exact diagram.not_categoricalOpen_octahedron weak noTetra lr distinct ab
        lp lq rp rq pa pb qa qb ha hb categorical
  exact ⟨WithLowerSet.ofLowerSet ⁻¹' S,
    (categoricalOpen_iff_twoMiddleChartConditions base p q paths only S lower).mpr restrictions,
    fun _ _ h => h⟩

/-- A retract of the survivor with at most two middle points inherits every
ordinary categorical-cover bound from the source. -/
theorem WeakDeletionOrderRetract.hasCategoricalOpenCover_of_atMostTwoMiddle
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] [Fintype C] (diagram : WeakDeletionOrderRetract x C)
    (weak : IsWeakPoint x) (connected : orderComponentCount P = 1)
    (few : (middle C).card ≤ 2) {k : Nat}
    (before : HasCategoricalOpenCover (WithLowerSet P) k) :
    HasCategoricalOpenCover (WithLowerSet C) k := by
  classical
  obtain ⟨base, paths⟩ := diagram.exists_reach weak connected
  by_cases diamond : HasStrictDiamond C
  · obtain ⟨p, q, pq, ⟨l, lp, lq⟩, ⟨u, pu, qu⟩⟩ := diamond
    have pMid : IsMiddle p := ⟨lp.not_isMin, pu.not_isMax⟩
    have qMid : IsMiddle q := ⟨lq.not_isMin, qu.not_isMax⟩
    have subset : ({p, q} : Finset C) ⊆ middle C := by
      simp [Finset.insert_subset_iff, mem_middle.mpr pMid, mem_middle.mpr qMid]
    have exactMiddle : ({p, q} : Finset C) = middle C :=
      Finset.eq_of_subset_of_card_le subset (by rw [Finset.card_pair pq]; exact few)
    have only (z : C) (mid : IsMiddle z) : z = p ∨ z = q := by
      have member : z ∈ ({p, q} : Finset C) := exactMiddle ▸ mem_middle.mpr mid
      simpa only [Finset.mem_insert, Finset.mem_singleton] using member
    by_cases pToQ : p ≤ q
    · exact diagram.hasCategoricalOpenCover_of_middleIncidentForest weak base paths
        (middleIncidentHasse_acyclic_of_two_comparable (lt_of_le_of_ne pToQ pq) only) before
    by_cases qToP : q ≤ p
    · exact diagram.hasCategoricalOpenCover_of_middleIncidentForest weak base paths
        (middleIncidentHasse_acyclic_of_two_comparable
          (lt_of_le_of_ne qToP pq.symm) (fun z mid => (only z mid).symm)) before
    · exact diagram.hasCategoricalOpenCover_of_bounded_two_middle weak base paths
        p q pToQ qToP only ⟨l, lp.le, lq.le⟩ ⟨u, pu.le, qu.le⟩ before
  · have unique : HasUniqueStrictIntermediates C := by
      intro l u p q lp pu lq qu
      by_contra different
      exact diamond ⟨p, q, different, ⟨l, lp, lq⟩, ⟨u, pu, qu⟩⟩
    exact diagram.hasCategoricalOpenCover_of_uniqueStrictIntermediates weak base paths unique before

/-- An ordinary rise across weak deletion forces at least three middle
points in every retract of the survivor that retains the larger category. -/
theorem three_le_middle_of_ordinary_rise_weakDeletion_retract
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] [Fintype C] (diagram : WeakDeletionOrderRetract x C)
    (weak : IsWeakPoint x) (connected : orderComponentCount P = 1)
    {a b : Nat} (rise : a < b) (before : HasCategoricalOpenCover (WithLowerSet P) a)
    (after : HasOrdinaryCategory (WithLowerSet C) b) :
    3 ≤ (middle C).card := by
  by_contra! few
  exact after.2 _ rise (diagram.hasCategoricalOpenCover_of_atMostTwoMiddle
    weak connected (by omega) before)

/-- The actual survivor of an ordinary rise under a connected weak deletion
has at least three middle points. -/
theorem three_le_middle_of_ordinary_rise_weakDeletion
    {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P] {x : P}
    (weak : IsWeakPoint x) (connected : orderComponentCount P = 1)
    {a b : Nat} (rise : a < b) (before : HasCategoricalOpenCover (WithLowerSet P) a)
    (after : HasOrdinaryCategory (WithLowerSet {z : P // z ≠ x}) b) :
    3 ≤ (middle {z : P // z ≠ x}).card :=
  three_le_middle_of_ordinary_rise_weakDeletion_retract (WeakDeletionOrderRetract.identity x)
    weak connected rise before after

#print axioms WeakDeletionOrderRetract.hasCategoricalOpenCover_of_bounded_two_middle
#print axioms WeakDeletionOrderRetract.hasCategoricalOpenCover_of_atMostTwoMiddle
#print axioms three_le_middle_of_ordinary_rise_weakDeletion_retract
#print axioms three_le_middle_of_ordinary_rise_weakDeletion

end FiniteTopology
