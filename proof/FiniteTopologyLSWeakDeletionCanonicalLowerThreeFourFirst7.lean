module

public import FiniteTopologyLSWeakDeletionCanonicalLowerThreeFourFirst7Second3
public import FiniteTopologyLSWeakDeletionCanonicalLowerThreeFourFirst7Second5
public import FiniteTopologyLSWeakDeletionCanonicalLowerThreeFourFirst7Second6
public import FiniteTopologyLSWeakDeletionCanonicalLowerThreeFourFirst7Second7

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue

open ObstructionStructure

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem canonicalLowerThreeFourAfter7 :
    allNonzeroSuffix 3 [0, 0, 0, 7] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 7] = [3, 5, 6, 7] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourAfter7And3
  · exact canonicalLowerThreeFourAfter7And5
  · exact canonicalLowerThreeFourAfter7And6
  · exact canonicalLowerThreeFourAfter7And7

#print axioms canonicalLowerThreeFourAfter7

end FiniteTopology.SortedLayerCatalogue
