module

public import FiniteTopologyModernSevenFiveTwoBeatFreeExclusion
public import ThirteenNoBeatShapeSupport

@[expose] public section

namespace FiniteTopology

open Set Topology ContinuousMap ObstructionStructure

universe u

theorem ordinary_le_target_succ_of_noBeat_weak_add_five
    {P : Type u} [PartialOrder P] [Fintype P] [Nontrivial P]
    (core : NoBeat P) {x : P} (conn : ∀ y, (comparabilitySetoid P).r y x)
    {a b : Nat} (two : 2 ≤ a) (size : Nat.card P ≤ a+5)
    (before : HasOrdinaryCategory (WithLowerSet P) a) (point : IsWeakPoint x)
    (after : HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ x}) b) :
    a ≤ b+1 := by
  classical
  obtain ⟨mins,mids,maxs,_⟩ := ThirteenNoBeatLayout.ordinary_weak_noBeat_level_counts_add_five core x conn size before point
  by_cases xMax : IsMax x
  · exact Nat.le_of_not_gt (fun small => before.2 _ small (cover_add_maximum_modern xMax after))
  have xMin : IsMin x :=
    (noBeat_weak_extremal_of_middle_le_two core mids.le point).resolve_right xMax
  have contractible : ContractibleSpace (WithUpperSet {y : P // x < y}) := by
    rcases point with lower | upper
    · letI := lower
      obtain ⟨p⟩ : Nonempty (WithUpperSet {y : P // y < x}) := inferInstance
      exact (xMin.not_lt p.ofUpperSet.property).elim
    · exact upper
  obtain ⟨link⟩ := twoMiddleUpperLink_of_contractible core mids.le contractible
  have noIso := nontrivial_connected_no_isolated x conn
  obtain ⟨geometry⟩ := link.survivorGeometry core xMin mins noIso
  have bound := geometry.maxima_sub_one_le xMin (maxs.symm ▸ two) noIso after
  omega

#print axioms ordinary_le_target_succ_of_noBeat_weak_add_five

end FiniteTopology
