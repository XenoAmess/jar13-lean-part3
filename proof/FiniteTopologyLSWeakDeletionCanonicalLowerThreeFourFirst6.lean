module

public import FiniteTopologyLSWeakDeletionCanonicalLowerThreeFourFirst6Second3
public import FiniteTopologyLSWeakDeletionCanonicalLowerThreeFourFirst6Second5
public import FiniteTopologyLSWeakDeletionCanonicalLowerThreeFourFirst6Second6
public import FiniteTopologyLSWeakDeletionCanonicalLowerThreeFourFirst6Second7
public import FiniteTopologyLSWeakDeletionCanonicalLowerThreeFourFirst6Second15

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue

open ObstructionStructure

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem canonicalLowerThreeFourAfter6 :
    allNonzeroSuffix 3 [0, 0, 0, 6] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 6] = [3, 5, 6, 7, 15] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourAfter6And3
  · exact canonicalLowerThreeFourAfter6And5
  · exact canonicalLowerThreeFourAfter6And6
  · exact canonicalLowerThreeFourAfter6And7
  · exact canonicalLowerThreeFourAfter6And15

#print axioms canonicalLowerThreeFourAfter6

end FiniteTopology.SortedLayerCatalogue
