module

public import FiniteTopologyLSWeakDeletionCanonicalLowerThreeFourData

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue

open ObstructionStructure

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem canonicalLowerThreeFourAfter3And6And3 :
    allNonzeroSuffix 1 [0, 0, 0, 3, 6, 3] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 3, 6, 3] = [3, 5, 6, 7, 15, 23, 31, 39, 43, 47, 55, 63] := by decide +kernel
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

private theorem canonicalLowerThreeFourAfter3And6And5 :
    allNonzeroSuffix 1 [0, 0, 0, 3, 6, 5] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 3, 6, 5] = [3, 5, 6, 7, 15, 23, 31, 39, 47, 55, 63] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

private theorem canonicalLowerThreeFourAfter3And6And6 :
    allNonzeroSuffix 1 [0, 0, 0, 3, 6, 6] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 3, 6, 6] = [3, 5, 6, 7, 15, 23, 31, 39, 47, 54, 55, 63] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)

private theorem canonicalLowerThreeFourAfter3And6And7 :
    allNonzeroSuffix 1 [0, 0, 0, 3, 6, 7] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 3, 6, 7] = [3, 5, 6, 7, 15, 23, 31, 47, 55, 63] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)

private theorem canonicalLowerThreeFourAfter3And6And15 :
    allNonzeroSuffix 1 [0, 0, 0, 3, 6, 15] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 3, 6, 15] = [3, 5, 6, 7, 15, 23, 31, 63] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)

private theorem canonicalLowerThreeFourAfter3And6And23 :
    allNonzeroSuffix 1 [0, 0, 0, 3, 6, 23] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 3, 6, 23] = [3, 5, 6, 7, 15, 23, 31, 63] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)

private theorem canonicalLowerThreeFourAfter3And6And31 :
    allNonzeroSuffix 1 [0, 0, 0, 3, 6, 31] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 3, 6, 31] = [3, 5, 6, 7, 15, 23, 31] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)

theorem canonicalLowerThreeFourAfter3And6 :
    allNonzeroSuffix 2 [0, 0, 0, 3, 6] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 3, 6] = [3, 5, 6, 7, 15, 23, 31] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourAfter3And6And3
  · exact canonicalLowerThreeFourAfter3And6And5
  · exact canonicalLowerThreeFourAfter3And6And6
  · exact canonicalLowerThreeFourAfter3And6And7
  · exact canonicalLowerThreeFourAfter3And6And15
  · exact canonicalLowerThreeFourAfter3And6And23
  · exact canonicalLowerThreeFourAfter3And6And31

#print axioms canonicalLowerThreeFourAfter3And6

end FiniteTopology.SortedLayerCatalogue
