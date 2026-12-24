module

public import FiniteTopologyLSWeakDeletionCanonicalLowerThreeFourData

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue

open ObstructionStructure

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem canonicalLowerThreeFourAfter7And5And3 :
    allNonzeroSuffix 1 [0, 0, 0, 7, 5, 3] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 7, 5, 3] = [3, 5, 6, 7, 23, 31, 39, 47, 55, 63] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)

private theorem canonicalLowerThreeFourAfter7And5And5 :
    allNonzeroSuffix 1 [0, 0, 0, 7, 5, 5] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 7, 5, 5] = [3, 5, 6, 7, 23, 31, 39, 47, 53, 55, 63] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)

private theorem canonicalLowerThreeFourAfter7And5And6 :
    allNonzeroSuffix 1 [0, 0, 0, 7, 5, 6] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 7, 5, 6] = [3, 5, 6, 7, 23, 31, 39, 47, 55, 63] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)

private theorem canonicalLowerThreeFourAfter7And5And7 :
    allNonzeroSuffix 1 [0, 0, 0, 7, 5, 7] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 7, 5, 7] = [3, 5, 6, 7, 23, 31, 47, 55, 63] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)

private theorem canonicalLowerThreeFourAfter7And5And23 :
    allNonzeroSuffix 1 [0, 0, 0, 7, 5, 23] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 7, 5, 23] = [3, 5, 6, 7, 23, 31, 63] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)

private theorem canonicalLowerThreeFourAfter7And5And31 :
    allNonzeroSuffix 1 [0, 0, 0, 7, 5, 31] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 7, 5, 31] = [3, 5, 6, 7, 23, 31] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)

theorem canonicalLowerThreeFourAfter7And5 :
    allNonzeroSuffix 2 [0, 0, 0, 7, 5] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 7, 5] = [3, 5, 6, 7, 23, 31] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourAfter7And5And3
  · exact canonicalLowerThreeFourAfter7And5And5
  · exact canonicalLowerThreeFourAfter7And5And6
  · exact canonicalLowerThreeFourAfter7And5And7
  · exact canonicalLowerThreeFourAfter7And5And23
  · exact canonicalLowerThreeFourAfter7And5And31

#print axioms canonicalLowerThreeFourAfter7And5

end FiniteTopology.SortedLayerCatalogue
