module

public import FiniteTopologyLSWeakDeletionCanonicalLowerThreeFourFirst5Second3
public import FiniteTopologyLSWeakDeletionCanonicalLowerThreeFourFirst5Second5
public import FiniteTopologyLSWeakDeletionCanonicalLowerThreeFourFirst5Second6
public import FiniteTopologyLSWeakDeletionCanonicalLowerThreeFourFirst5Second7
public import FiniteTopologyLSWeakDeletionCanonicalLowerThreeFourFirst5Second15

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue

open ObstructionStructure

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem canonicalLowerThreeFourAfter5 :
    allNonzeroSuffix 3 [0, 0, 0, 5] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 5] = [3, 5, 6, 7, 15] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourAfter5And3
  · exact canonicalLowerThreeFourAfter5And5
  · exact canonicalLowerThreeFourAfter5And6
  · exact canonicalLowerThreeFourAfter5And7
  · exact canonicalLowerThreeFourAfter5And15

#print axioms canonicalLowerThreeFourAfter5

end FiniteTopology.SortedLayerCatalogue
