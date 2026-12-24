module

public import FiniteTopologyLSWeakDeletionCanonicalLowerThreeFourData

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue

open ObstructionStructure

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem canonicalLowerThreeFourAfter3And3And3 :
    allNonzeroSuffix 1 [0, 0, 0, 3, 3, 3] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 3, 3, 3] = [3, 5, 6, 7, 15, 23, 27, 31, 39, 43, 47, 51, 55, 59, 63] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change canonicalLowerThreeFourTest [0, 0, 0, 3, 3, 3, 3] = true
    decide +kernel
  · change canonicalLowerThreeFourTest [0, 0, 0, 3, 3, 3, 5] = true
    decide +kernel
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · change canonicalLowerThreeFourTest [0, 0, 0, 3, 3, 3, 7] = true
    decide +kernel
  · change canonicalLowerThreeFourTest [0, 0, 0, 3, 3, 3, 15] = true
    decide +kernel
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · change canonicalLowerThreeFourTest [0, 0, 0, 3, 3, 3, 27] = true
    decide +kernel
  · change canonicalLowerThreeFourTest [0, 0, 0, 3, 3, 3, 31] = true
    decide +kernel
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm002 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · change canonicalLowerThreeFourTest [0, 0, 0, 3, 3, 3, 59] = true
    decide +kernel
  · change canonicalLowerThreeFourTest [0, 0, 0, 3, 3, 3, 63] = true
    decide +kernel

private theorem canonicalLowerThreeFourAfter3And3And5 :
    allNonzeroSuffix 1 [0, 0, 0, 3, 3, 5] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 3, 3, 5] = [3, 5, 6, 7, 15, 23, 27, 31, 39, 47, 55, 63] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · change canonicalLowerThreeFourTest [0, 0, 0, 3, 3, 5, 5] = true
    decide +kernel
  · change canonicalLowerThreeFourTest [0, 0, 0, 3, 3, 5, 6] = true
    decide +kernel
  · change canonicalLowerThreeFourTest [0, 0, 0, 3, 3, 5, 7] = true
    decide +kernel
  · change canonicalLowerThreeFourTest [0, 0, 0, 3, 3, 5, 15] = true
    decide +kernel
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · change canonicalLowerThreeFourTest [0, 0, 0, 3, 3, 5, 27] = true
    decide +kernel
  · change canonicalLowerThreeFourTest [0, 0, 0, 3, 3, 5, 31] = true
    decide +kernel
  · change canonicalLowerThreeFourTest [0, 0, 0, 3, 3, 5, 39] = true
    decide +kernel
  · change canonicalLowerThreeFourTest [0, 0, 0, 3, 3, 5, 47] = true
    decide +kernel
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · change canonicalLowerThreeFourTest [0, 0, 0, 3, 3, 5, 63] = true
    decide +kernel

private theorem canonicalLowerThreeFourAfter3And3And6 :
    allNonzeroSuffix 1 [0, 0, 0, 3, 3, 6] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 3, 3, 6] = [3, 5, 6, 7, 15, 23, 27, 31, 39, 47, 55, 63] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm048 (by decide +kernel)

private theorem canonicalLowerThreeFourAfter3And3And7 :
    allNonzeroSuffix 1 [0, 0, 0, 3, 3, 7] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 3, 3, 7] = [3, 5, 6, 7, 15, 23, 27, 31, 47, 55, 63] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · change canonicalLowerThreeFourTest [0, 0, 0, 3, 3, 7, 7] = true
    decide +kernel
  · change canonicalLowerThreeFourTest [0, 0, 0, 3, 3, 7, 15] = true
    decide +kernel
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · change canonicalLowerThreeFourTest [0, 0, 0, 3, 3, 7, 27] = true
    decide +kernel
  · change canonicalLowerThreeFourTest [0, 0, 0, 3, 3, 7, 31] = true
    decide +kernel
  · change canonicalLowerThreeFourTest [0, 0, 0, 3, 3, 7, 47] = true
    decide +kernel
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm006 (by decide +kernel)
  · change canonicalLowerThreeFourTest [0, 0, 0, 3, 3, 7, 63] = true
    decide +kernel

private theorem canonicalLowerThreeFourAfter3And3And15 :
    allNonzeroSuffix 1 [0, 0, 0, 3, 3, 15] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 3, 3, 15] = [3, 5, 6, 7, 15, 23, 27, 31, 63] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · change canonicalLowerThreeFourTest [0, 0, 0, 3, 3, 15, 15] = true
    decide +kernel
  · change canonicalLowerThreeFourTest [0, 0, 0, 3, 3, 15, 23] = true
    decide +kernel
  · change canonicalLowerThreeFourTest [0, 0, 0, 3, 3, 15, 27] = true
    decide +kernel
  · change canonicalLowerThreeFourTest [0, 0, 0, 3, 3, 15, 31] = true
    decide +kernel
  · change canonicalLowerThreeFourTest [0, 0, 0, 3, 3, 15, 63] = true
    decide +kernel

private theorem canonicalLowerThreeFourAfter3And3And23 :
    allNonzeroSuffix 1 [0, 0, 0, 3, 3, 23] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 3, 3, 23] = [3, 5, 6, 7, 15, 23, 27, 31, 63] := by decide +kernel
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

private theorem canonicalLowerThreeFourAfter3And3And27 :
    allNonzeroSuffix 1 [0, 0, 0, 3, 3, 27] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 3, 3, 27] = [3, 5, 6, 7, 15, 23, 27, 31, 63] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · exact canonicalLowerThreeFourTest_of_decreasing canonicalLowerThreeFourPerm001 (by decide +kernel)
  · change canonicalLowerThreeFourTest [0, 0, 0, 3, 3, 27, 27] = true
    decide +kernel
  · change canonicalLowerThreeFourTest [0, 0, 0, 3, 3, 27, 31] = true
    decide +kernel
  · change canonicalLowerThreeFourTest [0, 0, 0, 3, 3, 27, 63] = true
    decide +kernel

private theorem canonicalLowerThreeFourAfter3And3And31 :
    allNonzeroSuffix 1 [0, 0, 0, 3, 3, 31] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 3, 3, 31] = [3, 5, 6, 7, 15, 23, 27, 31] := by decide +kernel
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
  · change canonicalLowerThreeFourTest [0, 0, 0, 3, 3, 31, 31] = true
    decide +kernel

theorem canonicalLowerThreeFourAfter3And3 :
    allNonzeroSuffix 2 [0, 0, 0, 3, 3] canonicalLowerThreeFourTest = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have exactOptions : upperChoices [0, 0, 0, 3, 3] = [3, 5, 6, 7, 15, 23, 27, 31] := by decide +kernel
  rw [exactOptions] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact canonicalLowerThreeFourAfter3And3And3
  · exact canonicalLowerThreeFourAfter3And3And5
  · exact canonicalLowerThreeFourAfter3And3And6
  · exact canonicalLowerThreeFourAfter3And3And7
  · exact canonicalLowerThreeFourAfter3And3And15
  · exact canonicalLowerThreeFourAfter3And3And23
  · exact canonicalLowerThreeFourAfter3And3And27
  · exact canonicalLowerThreeFourAfter3And3And31

#print axioms canonicalLowerThreeFourAfter3And3

end FiniteTopology.SortedLayerCatalogue
