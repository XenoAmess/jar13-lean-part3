module

public import FiniteTopologyLSWeakDeletionCanonicalLowerThreeFourFirst3Second3
public import FiniteTopologyLSWeakDeletionCanonicalLowerThreeFourFirst3Second5
public import FiniteTopologyLSWeakDeletionCanonicalLowerThreeFourFirst3Second6
public import FiniteTopologyLSWeakDeletionCanonicalLowerThreeFourFirst3Second7
public import FiniteTopologyLSWeakDeletionCanonicalLowerThreeFourFirst3Second15

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue

open ObstructionStructure

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem canonicalLowerThreeFourAfter3 :
    allNonzeroSuffix 3 [0, 0, 0, 3] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 3] = [3, 5, 6, 7, 15] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourAfter3And3
  · exact canonicalLowerThreeFourAfter3And5
  · exact canonicalLowerThreeFourAfter3And6
  · exact canonicalLowerThreeFourAfter3And7
  · exact canonicalLowerThreeFourAfter3And15

#print axioms canonicalLowerThreeFourAfter3

end FiniteTopology.SortedLayerCatalogue
