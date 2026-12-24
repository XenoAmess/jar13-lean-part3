module

public import FiniteTopology
public import FiniteTopologyLS
public import FiniteTopologyLSDiscreteMaxima
public import FiniteTopologyLSWeakDeletionHighTargetAntichainNoShared
public import FiniteTopologyLSWeakDeletionHighTargetAntichainOneShared
public import FiniteTopologyLSWeakDeletionHighTargetRetractObstructions
public import FiniteTopologyObstructionStructure
public import FiniteTopologyStructure
public import FiniteTopologyWeakPointSpace

@[expose] public section

namespace FiniteTopology

open Set Topology ObstructionStructure

universe u v

/-- If every pair of common middle points is equal, the two maximal
points cannot lie in one source chart at tight target category. -/
theorem two_maxima_separated_of_weakDeletion_three_middle_at_most_one_shared
    {P : Type u} [PartialOrder P] [Finite P] {x : P}
    {C : Type v} [PartialOrder C] [Fintype C] (d : WeakDeletionOrderRetract x C)
    (weak : IsWeakPoint x) (core : NoBeat C)
    (noIsolated : ∀ z : C, ¬ (IsMin z ∧ IsMax z))
    (fewMinima : (minima C).card ≤ 3) (fewMiddle : (middle C).card ≤ 3)
    (anti : ∀ {u v : C}, IsMiddle u → IsMiddle v → ¬ u < v)
    (ordinary : HasOrdinaryCategory (WithLowerSet C) (maxima C).card)
    {a b : C} (am : IsMax a) (bm : IsMax b) (ab : a ≠ b)
    (atMostOne : ∀ {m n : C}, IsMiddle m → m < a → m < b →
      IsMiddle n → n < a → n < b → m = n)
    {U : Set (WithLowerSet P)} (ha : WithLowerSet.toLowerSet (d.toSource a) ∈ U)
    (hb : WithLowerSet.toLowerSet (d.toSource b) ∈ U) : ¬ IsCategoricalOpen U := by
  classical
  by_cases shared : ∃ m, IsMiddle m ∧ m < a ∧ m < b
  · obtain ⟨m,mm,ma,mb⟩ := shared
    exact two_maxima_separated_of_weakDeletion_three_middle_one_shared
      d weak core fewMinima fewMiddle anti ordinary am bm ab mm ma mb
      (fun zm za zb => atMostOne zm za zb mm ma mb) ha hb
  · exact two_maxima_separated_of_weakDeletion_three_middle_no_shared
      d weak core noIsolated fewMinima fewMiddle ordinary am bm ab
      (fun zm za zb => shared ⟨_,zm,za,zb⟩) ha hb

end FiniteTopology
