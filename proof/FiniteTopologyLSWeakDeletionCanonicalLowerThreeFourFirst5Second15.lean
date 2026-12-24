module

public import FiniteTopologyLSWeakDeletionCanonicalLowerThreeFourData

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue

open ObstructionStructure

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem canonicalLowerThreeFourAfter5And15And3 :
    allNonzeroSuffix 1 [0, 0, 0, 5, 15, 3] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 5, 15, 3] = [3, 5, 6, 7, 15, 39, 47, 63] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)

private theorem canonicalLowerThreeFourAfter5And15And5 :
    allNonzeroSuffix 1 [0, 0, 0, 5, 15, 5] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 5, 15, 5] = [3, 5, 6, 7, 15, 39, 45, 47, 63] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)

private theorem canonicalLowerThreeFourAfter5And15And6 :
    allNonzeroSuffix 1 [0, 0, 0, 5, 15, 6] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 5, 15, 6] = [3, 5, 6, 7, 15, 39, 47, 63] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)

private theorem canonicalLowerThreeFourAfter5And15And7 :
    allNonzeroSuffix 1 [0, 0, 0, 5, 15, 7] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 5, 15, 7] = [3, 5, 6, 7, 15, 47, 63] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)

private theorem canonicalLowerThreeFourAfter5And15And15 :
    allNonzeroSuffix 1 [0, 0, 0, 5, 15, 15] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 5, 15, 15] = [3, 5, 6, 7, 15, 63] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm024 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm024 (by decide +kernel)

theorem canonicalLowerThreeFourAfter5And15 :
    allNonzeroSuffix 2 [0, 0, 0, 5, 15] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 5, 15] = [3, 5, 6, 7, 15] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourAfter5And15And3
  · exact canonicalLowerThreeFourAfter5And15And5
  · exact canonicalLowerThreeFourAfter5And15And6
  · exact canonicalLowerThreeFourAfter5And15And7
  · exact canonicalLowerThreeFourAfter5And15And15

#print axioms canonicalLowerThreeFourAfter5And15

end FiniteTopology.SortedLayerCatalogue
