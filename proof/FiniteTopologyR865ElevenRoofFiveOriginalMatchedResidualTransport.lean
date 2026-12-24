module

public import ThirteenActualElevenFiveRoofResidualsClosed
public import FiniteTopologyLSTallThreeRoofRelabeling
public import FiniteTopologyLSThirteenRoofOrientation

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers

open Topology ObstructionStructure MaximalCensusReferee ThirteenRoofOrientation
universe u

theorem excludes_matched_original_residual_survivor {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P] {x : P}
    (small : Nat.card P ≤ 13) (weak : IsWeakPoint x)
    (rigid : ∀ y d : P, x ≠ y → BeatDominatedBy y d → d = x)
    (first : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    (missing : ¬ HasCategoricalOpenCover
      (WithLowerSet (IteratedSubdivision {z : P // z ≠ x} 1)) 2)
    {t : Finset {z : P // z ≠ x}} (path : BeatDeletionPath Finset.univ t)
    {row : Rows} (listed : row ∈ ThirteenActualElevenFiveRoofResidualsClosed.rows)
    (matched : TallRoofRelabeling.matches (n:=11) row t) : False := by
  obtain ⟨order,direct | dual⟩ := matched
  · obtain ⟨labels⟩ := direct
    exact ThirteenActualElevenFiveRoofResidualsClosed.excludes small weak rigid first missing path listed order labels
  · obtain ⟨labels⟩ := dual
    let R := {z : Pᵒᵈ // z ≠ OrderDual.toDual x}
    let flipped : Finset R := t
    have pathDual : BeatDeletionPath (Finset.univ : Finset R) flipped := beatPath_dual path
    let dualLabels : CategoryOrder order ≃o flipped := labels.dual
    have rigidDual (y d : Pᵒᵈ) (different : OrderDual.toDual x ≠ y)
        (beat : BeatDominatedBy y d) : d = OrderDual.toDual x :=
      rigid (OrderDual.ofDual y) (OrderDual.ofDual d) different (dominated_of_dual beat)
    have missingDual : ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision R 1)) 2 :=
      fun cover => missing (firstCover_dual cover)
    exact ThirteenActualElevenFiveRoofResidualsClosed.excludes (P := Pᵒᵈ) small (weakPoint_dual weak) rigidDual
      (firstCover_dual first) missingDual pathDual listed order dualLabels

#print axioms excludes_matched_original_residual_survivor

end FiniteTopology.R865OriginalElevenRoofCovers
