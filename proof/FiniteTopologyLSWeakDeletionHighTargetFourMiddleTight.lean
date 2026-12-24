module

public import FiniteTopology
public import FiniteTopologyLS
public import FiniteTopologyLSDiscreteMaxima
public import FiniteTopologyLSWeakDeletionHighTargetBoundaryShape
public import FiniteTopologyLSWeakDeletionHighTargetFourMiddleAntichain
public import FiniteTopologyLSWeakDeletionHighTargetFourMiddleForkPair
public import FiniteTopologyLSWeakDeletionHighTargetFourMiddleStructure
public import FiniteTopologyLSWeakDeletionHighTargetRetractObstructions
public import FiniteTopologyObstructionStructure
public import FiniteTopologyStructure
public import FiniteTopologyWeakPointSpace

@[expose] public section

namespace FiniteTopology

open Set Topology ObstructionStructure

universe u v

theorem two_maxima_separated_of_weakDeletion_two_minima_four_middle
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] [Fintype C] (d : WeakDeletionOrderRetract x C)
    (weak : IsWeakPoint x) (core : NoBeat C)
    (noIsolated : ∀ z : C, ¬ (IsMin z ∧ IsMax z))
    (fewMinima : (minima C).card ≤ 2) (fewMiddle : (middle C).card ≤ 4)
    (ordinary : HasOrdinaryCategory (WithLowerSet C) (maxima C).card)
    {a b : C} (am : IsMax a) (bm : IsMax b) (ab : a ≠ b)
    {U : Set (WithLowerSet P)} (ha : WithLowerSet.toLowerSet (d.toSource a) ∈ U)
    (hb : WithLowerSet.toLowerSet (d.toSource b) ∈ U) : ¬ IsCategoricalOpen U := by
  rcases two_minima_four_middle_shape core fewMinima fewMiddle with anti | hasFork
  · exact two_maxima_separated_of_weakDeletion_four_middle_antichain d weak core
      noIsolated fewMinima fewMiddle anti ordinary am bm ab ha hb
  · obtain ⟨fork⟩ := hasFork
    exact two_maxima_separated_of_weakDeletion_four_middle_fork d weak core
      noIsolated fewMinima fork ordinary am bm ab ha hb

/-- The target's maximal count is a lower bound for the source whenever the
target retract is beat-free of tight category and has two minima and at most four middle points. -/
theorem maxima_card_le_sourceOrdinary_of_weakDeletion_two_minima_four_middle_tight
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] [Fintype C] (d : WeakDeletionOrderRetract x C)
    (weak : IsWeakPoint x) (core : NoBeat C)
    (noIsolated : ∀ z : C, ¬ (IsMin z ∧ IsMax z))
    (fewMinima : (minima C).card ≤ 2) (fewMiddle : (middle C).card ≤ 4)
    (ordinary : HasOrdinaryCategory (WithLowerSet C) (maxima C).card)
    {a : Nat} (cover : HasCategoricalOpenCover (WithLowerSet P) a) :
    (maxima C).card ≤ a :=
  maxima_card_le_of_separating_weakDeletion_charts d
    (two_maxima_separated_of_weakDeletion_two_minima_four_middle d weak core
      noIsolated fewMinima fewMiddle ordinary) cover

end FiniteTopology
