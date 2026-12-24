module

public import FiniteTopologyLegacySubdivisionDual

public import FiniteTopologyLSCommutingBeatDeletion
public import FiniteTopologyLSWeakDeletionFirstMixedCocycleColouring
public import FiniteTopologyDuality

@[expose] public section

namespace FiniteTopology.ThirteenRoofOrientation

open Topology
universe u

theorem firstCover_dual {P : Type u} [PartialOrder P] [Finite P]
    (first : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision Pᵒᵈ 1)) 2 :=
  first.of_homeomorph (lowerSetHomeomorph (firstSubdivision_dual_orderIso P).symm)

theorem weakPoint_dual {P : Type u} [PartialOrder P] [Finite P] {x : P}
    (weak : IsWeakPoint x) : IsWeakPoint (OrderDual.toDual x) := by
  rcases weak with lower | upper
  · right
    change ContractibleSpace (WithLowerSet {p : P // p < x})
    exact (contractible_upperSet_iff_lowerSet _).mp lower
  · left
    change ContractibleSpace (WithLowerSet {p : P // x < p})
    exact (contractible_upperSet_iff_lowerSet _).mp upper

theorem beatPath_dual {P : Type u} [PartialOrder P] [DecidableEq P]
    {s t : Finset P} (path : BeatDeletionPath s t) :
    @BeatDeletionPath Pᵒᵈ _ _ s t := by
  induction path with
  | done s => exact @BeatDeletionPath.done Pᵒᵈ _ _ s
  | step y beat _tail ih =>
    rcases beat with up | down
    · exact .step y (Or.inr up) ih
    · exact .step y (Or.inl down) ih

theorem dominated_of_dual {P : Type u} [PartialOrder P] {y z : P}
    (dominated : BeatDominatedBy (OrderDual.toDual y) (OrderDual.toDual z)) :
    BeatDominatedBy y z := by
  exact dominated.elim Or.inr Or.inl
theorem mixedColouring_of_dual_labelled_survivor_core
    {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P] {x : P}
    (weak : IsWeakPoint x)
    (first : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    {t : Finset {z : P // z ≠ x}} (path : BeatDeletionPath Finset.univ t)
    {n : Nat} {rows : Rows} (order : StrictOrder n rows)
    (labels : (CategoryOrder order)ᵒᵈ ≃o t) :
    HasFirstMixedCocycleColouring (CategoryOrder order) := by
  let Q := {z : P // z ≠ x}
  let R := {z : Pᵒᵈ // z ≠ OrderDual.toDual x}
  let flipped : Finset R := t
  have pathDual : BeatDeletionPath (Finset.univ : Finset R) flipped :=
    beatPath_dual path
  let dualLabels : CategoryOrder order ≃o flipped := labels.dual
  exact firstMixedCocycleColouring_of_labelled_survivor_core
    (weakPoint_dual weak) (firstCover_dual first) pathDual order dualLabels

#print axioms weakPoint_dual
#print axioms beatPath_dual
#print axioms mixedColouring_of_dual_labelled_survivor_core
end FiniteTopology.ThirteenRoofOrientation
