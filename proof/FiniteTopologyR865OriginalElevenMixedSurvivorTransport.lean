module

public import FiniteTopologyLSThirteenRoofOrientation
public import FiniteTopologyLSTallThreeRoofRelabeling

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers

open Topology MaximalCensusReferee
universe u

/-- Use an existing mixed-cocycle denial on the original normalized order in
either orientation of an actual beat survivor after weak deletion. -/
theorem excludes_matched_mixed_survivor
    {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P] {x : P}
    (weak : IsWeakPoint x)
    (first : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    {t : Finset {z : P // z ≠ x}} (path : BeatDeletionPath Finset.univ t)
    {row : Rows} (matched : TallRoofRelabeling.matches (n := 11) row t)
    (denied : ∀ order : StrictOrder 11 row, ¬ HasFirstMixedCocycleColouring (CategoryOrder order)) :
    False := by
  obtain ⟨order, direct | opposite⟩ := matched
  · obtain ⟨labels⟩ := direct
    exact denied order (firstMixedCocycleColouring_of_labelled_survivor_core
      weak first path order labels)
  · obtain ⟨labels⟩ := opposite
    exact denied order (ThirteenRoofOrientation.mixedColouring_of_dual_labelled_survivor_core
      weak first path order labels)

#print axioms excludes_matched_mixed_survivor

end FiniteTopology.R865OriginalElevenRoofCovers
