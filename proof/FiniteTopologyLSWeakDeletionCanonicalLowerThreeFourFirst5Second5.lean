module

public import FiniteTopologyLSWeakDeletionCanonicalLowerThreeFourData

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue

open ObstructionStructure

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem canonicalLowerThreeFourAfter5And5And3 :
    allNonzeroSuffix 1 [0, 0, 0, 5, 5, 3] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 5, 5, 3] = [3, 5, 6, 7, 15, 23, 29, 31, 39, 47, 55, 63] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)

private theorem canonicalLowerThreeFourAfter5And5And5 :
    allNonzeroSuffix 1 [0, 0, 0, 5, 5, 5] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 5, 5, 5] = [3, 5, 6, 7, 15, 23, 29, 31, 39, 45, 47, 53, 55, 61, 63] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm024 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm024 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm024 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm024 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm024 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm024 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm024 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm024 (by decide +kernel)

private theorem canonicalLowerThreeFourAfter5And5And6 :
    allNonzeroSuffix 1 [0, 0, 0, 5, 5, 6] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 5, 5, 6] = [3, 5, 6, 7, 15, 23, 29, 31, 39, 47, 55, 63] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm024 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm024 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm024 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm024 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm024 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm024 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm024 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm024 (by decide +kernel)

private theorem canonicalLowerThreeFourAfter5And5And7 :
    allNonzeroSuffix 1 [0, 0, 0, 5, 5, 7] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 5, 5, 7] = [3, 5, 6, 7, 15, 23, 29, 31, 47, 55, 63] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm024 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm024 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm024 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm024 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm024 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm024 (by decide +kernel)

private theorem canonicalLowerThreeFourAfter5And5And15 :
    allNonzeroSuffix 1 [0, 0, 0, 5, 5, 15] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 5, 5, 15] = [3, 5, 6, 7, 15, 23, 29, 31, 63] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm024 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm024 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm024 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm024 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm024 (by decide +kernel)

private theorem canonicalLowerThreeFourAfter5And5And23 :
    allNonzeroSuffix 1 [0, 0, 0, 5, 5, 23] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 5, 5, 23] = [3, 5, 6, 7, 15, 23, 29, 31, 63] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)

private theorem canonicalLowerThreeFourAfter5And5And29 :
    allNonzeroSuffix 1 [0, 0, 0, 5, 5, 29] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 5, 5, 29] = [3, 5, 6, 7, 15, 23, 29, 31, 63] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm024 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm024 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm024 (by decide +kernel)

private theorem canonicalLowerThreeFourAfter5And5And31 :
    allNonzeroSuffix 1 [0, 0, 0, 5, 5, 31] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 5, 5, 31] = [3, 5, 6, 7, 15, 23, 29, 31] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm024 (by decide +kernel)

theorem canonicalLowerThreeFourAfter5And5 :
    allNonzeroSuffix 2 [0, 0, 0, 5, 5] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 5, 5] = [3, 5, 6, 7, 15, 23, 29, 31] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourAfter5And5And3
  · exact canonicalLowerThreeFourAfter5And5And5
  · exact canonicalLowerThreeFourAfter5And5And6
  · exact canonicalLowerThreeFourAfter5And5And7
  · exact canonicalLowerThreeFourAfter5And5And15
  · exact canonicalLowerThreeFourAfter5And5And23
  · exact canonicalLowerThreeFourAfter5And5And29
  · exact canonicalLowerThreeFourAfter5And5And31

#print axioms canonicalLowerThreeFourAfter5And5

end FiniteTopology.SortedLayerCatalogue
