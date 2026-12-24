module

public import FiniteTopologyR865ElevenRoofFiveOriginalMatchedResidualTransport
public import FiniteTopologyR865OriginalElevenMixedSurvivorTransport

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers

open Topology MaximalCensusReferee ThirteenRoofOrientation
universe u

inductive OriginalTwoRelationModelDisposition (row : Rows) : Prop
  | firstCovered (cover : ∀ order : StrictOrder 11 row,
      HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2)
  | mixedDenied (denial : ∀ order : StrictOrder 11 row,
      ¬ HasFirstMixedCocycleColouring (CategoryOrder order))
  | markedResidual (found : row ∈ ThirteenActualElevenFiveRoofResidualsClosed.rows)

/-- Transport each original disposition to either orientation of an actual
survivor. The two marked cases retain the original rigidity hypothesis. -/
theorem excludes_at_actual_two_relation_model
    {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P] {x : P}
    (small : Nat.card P ≤ 13) (weak : IsWeakPoint x)
    (rigid : ∀ y d : P, x ≠ y → BeatDominatedBy y d → d = x)
    (first : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    (missing : ¬ HasCategoricalOpenCover
      (WithLowerSet (IteratedSubdivision {z : P // z ≠ x} 1)) 2)
    {t : Finset {z : P // z ≠ x}} (path : BeatDeletionPath Finset.univ t)
    {row : Rows} (proof : OriginalTwoRelationModelDisposition row)
    (matched : TallRoofRelabeling.matches (n := 11) row t) : False := by
  cases proof with
  | firstCovered cover =>
    have core : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision t 1)) 2 := by
      obtain ⟨order, direct | reversed⟩ := matched
      · obtain ⟨labels⟩ := direct
        exact (cover order).of_homeomorph
          (lowerSetHomeomorph (iteratedSubdivision_congr labels.symm 1))
      · obtain ⟨labels⟩ := reversed
        exact (firstCover_dual (cover order)).of_homeomorph
          (lowerSetHomeomorph (iteratedSubdivision_congr labels.symm 1))
    let Q := {z : P // z ≠ x}
    let full : (Finset.univ : Finset Q) ≃o Q :=
      ⟨⟨Subtype.val, fun p => ⟨p, Finset.mem_univ p⟩, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
    obtain ⟨reduction⟩ := path.lowerSubdivisionHomotopyEquiv 1
    exact missing ((core.of_homotopyEquiv reduction).of_homeomorph
      (lowerSetHomeomorph (iteratedSubdivision_congr full.symm 1)))
  | mixedDenied denial =>
    exact excludes_matched_mixed_survivor weak first path matched denial
  | markedResidual found =>
    exact excludes_matched_original_residual_survivor small weak rigid first missing path found matched

#print axioms excludes_at_actual_two_relation_model

end FiniteTopology.R865OriginalElevenRoofCovers

