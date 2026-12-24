module

public import FiniteTopologyLSWeakDeletionCanonicalLowerThreeFourData

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue

open ObstructionStructure

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem canonicalLowerThreeFourAfter6And6And3 :
    allNonzeroSuffix 1 [0, 0, 0, 6, 6, 3] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 6, 6, 3] = [3, 5, 6, 7, 15, 23, 30, 31, 39, 47, 55, 63] := by decide +kernel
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

private theorem canonicalLowerThreeFourAfter6And6And5 :
    allNonzeroSuffix 1 [0, 0, 0, 6, 6, 5] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 6, 6, 5] = [3, 5, 6, 7, 15, 23, 30, 31, 39, 47, 55, 63] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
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

private theorem canonicalLowerThreeFourAfter6And6And6 :
    allNonzeroSuffix 1 [0, 0, 0, 6, 6, 6] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 6, 6, 6] = [3, 5, 6, 7, 15, 23, 30, 31, 39, 46, 47, 54, 55, 62, 63] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)

private theorem canonicalLowerThreeFourAfter6And6And7 :
    allNonzeroSuffix 1 [0, 0, 0, 6, 6, 7] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 6, 6, 7] = [3, 5, 6, 7, 15, 23, 30, 31, 47, 55, 63] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)

private theorem canonicalLowerThreeFourAfter6And6And15 :
    allNonzeroSuffix 1 [0, 0, 0, 6, 6, 15] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 6, 6, 15] = [3, 5, 6, 7, 15, 23, 30, 31, 63] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)

private theorem canonicalLowerThreeFourAfter6And6And23 :
    allNonzeroSuffix 1 [0, 0, 0, 6, 6, 23] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 6, 6, 23] = [3, 5, 6, 7, 15, 23, 30, 31, 63] := by decide +kernel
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

private theorem canonicalLowerThreeFourAfter6And6And30 :
    allNonzeroSuffix 1 [0, 0, 0, 6, 6, 30] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 6, 6, 30] = [3, 5, 6, 7, 15, 23, 30, 31, 63] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)

private theorem canonicalLowerThreeFourAfter6And6And31 :
    allNonzeroSuffix 1 [0, 0, 0, 6, 6, 31] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 6, 6, 31] = [3, 5, 6, 7, 15, 23, 30, 31] := by decide +kernel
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
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)

theorem canonicalLowerThreeFourAfter6And6 :
    allNonzeroSuffix 2 [0, 0, 0, 6, 6] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 6, 6] = [3, 5, 6, 7, 15, 23, 30, 31] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourAfter6And6And3
  · exact canonicalLowerThreeFourAfter6And6And5
  · exact canonicalLowerThreeFourAfter6And6And6
  · exact canonicalLowerThreeFourAfter6And6And7
  · exact canonicalLowerThreeFourAfter6And6And15
  · exact canonicalLowerThreeFourAfter6And6And23
  · exact canonicalLowerThreeFourAfter6And6And30
  · exact canonicalLowerThreeFourAfter6And6And31

#print axioms canonicalLowerThreeFourAfter6And6

end FiniteTopology.SortedLayerCatalogue
