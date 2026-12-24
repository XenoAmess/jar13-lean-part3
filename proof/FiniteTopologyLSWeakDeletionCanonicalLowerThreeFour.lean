module

public import FiniteTopologyLSWeakDeletionCanonicalLowerThreeFourFirst3
public import FiniteTopologyLSWeakDeletionCanonicalLowerThreeFourFirst5
public import FiniteTopologyLSWeakDeletionCanonicalLowerThreeFourFirst6
public import FiniteTopologyLSWeakDeletionCanonicalLowerThreeFourFirst7

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue

open ObstructionStructure

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem canonicalLowerThreeFour_checked :
    allNonzeroSuffix 4 [0, 0, 0] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0] = [3, 5, 6, 7] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourAfter3
  · exact canonicalLowerThreeFourAfter5
  · exact canonicalLowerThreeFourAfter6
  · exact canonicalLowerThreeFourAfter7

theorem mem_canonicalLowerThreeFour {initial : Rows}
    (enumerated : initial ∈ withoutDownBeat 7)
    (minima : initialMinima 3 initial = true)
    (canonical : canonicalLowerCheck 3 4 initial = true) : initial ∈ canonicalLowerThreeFour :=
  mem_canonicalLowerRoster_of_checked (k := 3) (m := 4) (roster := canonicalLowerThreeFour)
    canonicalLowerThreeFour_checked enumerated minima canonical

#print axioms canonicalLowerThreeFour_checked
#print axioms mem_canonicalLowerThreeFour

end FiniteTopology.SortedLayerCatalogue
