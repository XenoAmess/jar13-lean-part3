module

public import FiniteTopologyR865ArchivedRoof3FirstCovers
public import FiniteTopologyLSTallThreeRoofRelabeling
public import FiniteTopologyR865OriginalExtremaFirstCover
public import FiniteTopologyLSWeakDeletionFirstMixedCocycleColouring

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofCovers

open Topology MaximalCensusReferee
universe u

/-- Each archived chart has a two-set first cover on its particular old model. -/
def FirstCoverRows (rows : List Rows) : Prop :=
  ∀ {row}, row ∈ rows → ∀ order : StrictOrder 11 row,
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder order) 1)) 2

theorem FirstCoverRows.append {left right : List Rows}
    (firstLeft : FirstCoverRows left) (firstRight : FirstCoverRows right) :
    FirstCoverRows (left ++ right) := by
  intro row valid order
  obtain source | source := List.mem_append.mp valid
  · exact firstLeft source order
  · exact firstRight source order

theorem FirstCoverRows.first_of_match {models : List Rows} (checked : FirstCoverRows models)
    {row : Rows} (listed : row ∈ models) {Q : Type u} [PartialOrder Q] [Finite Q]
    (matched : TallRoofRelabeling.matches (n := 11) row Q) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision Q 1)) 2 := by
  obtain ⟨order, direct | opposite⟩ := matched
  · obtain ⟨labels⟩ := direct
    exact (checked listed order).of_homeomorph
      (lowerSetHomeomorph (iteratedSubdivision_congr labels.symm 1))
  · obtain ⟨labels⟩ := opposite
    have reversed := (checked listed order).of_homeomorph
      (lowerSetHomeomorph (R865FirstRiseExtrema.firstSubdivision_dual_orderIso (CategoryOrder order)).symm)
    exact reversed.of_homeomorph
      (lowerSetHomeomorph (iteratedSubdivision_congr labels.symm 1))

theorem first_cover_of_matched_actual_survivor {P : Type u} [PartialOrder P] [Fintype P]
    [DecidableEq P] {t : Finset P} (path : BeatDeletionPath Finset.univ t)
    {models : List Rows} (checked : FirstCoverRows models)
    {row : Rows} (listed : row ∈ models) (matched : TallRoofRelabeling.matches (n := 11) row t) :
    HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2 := by
  let full : (Finset.univ : Finset P) ≃o P :=
    ⟨⟨Subtype.val, fun p => ⟨p, Finset.mem_univ p⟩, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
  obtain ⟨reduction⟩ := path.lowerSubdivisionHomotopyEquiv 1
  exact ((FirstCoverRows.first_of_match checked listed matched).of_homotopyEquiv reduction).of_homeomorph
    (lowerSetHomeomorph (iteratedSubdivision_congr full.symm 1))

#print axioms FirstCoverRows.append
#print axioms FirstCoverRows.first_of_match
#print axioms first_cover_of_matched_actual_survivor

end FiniteTopology.R865OriginalElevenRoofCovers
