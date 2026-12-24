module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim435OriginalLowerRosterWitnesses

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem lowDim435OriginalLowerFirst9Second3 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 9, 3] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 9, 3] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 27, 29, 31, 39, 43, 47, 59, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 3, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 3, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 3, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 3, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 3, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 3, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 3, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 3, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 3, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 3, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 3, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 3, 27] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 3, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 3, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 3, 39] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 3, 43] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 3, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 3, 59] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 3, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst9Second5 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 9, 5] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 9, 5] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 27, 29, 31, 39, 45, 47, 61, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 5, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 5, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 5, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 5, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 5, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 5, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 5, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 5, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 5, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 5, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 5, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 5, 27] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 5, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 5, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 5, 39] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 5, 45] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 5, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 5, 61] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 5, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst9Second6 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 9, 6] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 9, 6] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 27, 29, 31, 39, 46, 47, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 6, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 6, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 6, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 6, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 6, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 6, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 6, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 6, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 6, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 6, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 6, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 6, 27] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 6, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 6, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 6, 39] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 6, 46] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 6, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 6, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst9Second7 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 9, 7] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 9, 7] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 27, 29, 31, 47, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 7, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 7, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 7, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 7, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 7, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 7, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 7, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 7, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 7, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 7, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 7, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 7, 27] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 7, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 7, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 7, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 7, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst9Second9 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 9, 9] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 9, 9] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 27, 29, 31, 43, 45, 47, 57, 59, 61, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 9, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 9, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 9, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 9, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 9, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 9, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 9, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 9, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 9, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 9, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 9, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 9, 27] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 9, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 9, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 9, 43] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 9, 45] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 9, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 9, 57] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 9, 59] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 9, 61] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 9, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst9Second10 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 9, 10] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 9, 10] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 27, 29, 31, 43, 46, 47, 59, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 10, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 10, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 10, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 10, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 10, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 10, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 10, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 10, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 10, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 10, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 10, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 10, 27] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 10, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 10, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 10, 43] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 10, 46] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 10, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 10, 59] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 10, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst9Second11 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 9, 11] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 9, 11] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 27, 29, 31, 47, 59, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 11, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 11, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 11, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 11, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 11, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 11, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 11, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 11, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 11, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 11, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 11, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 11, 27] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 11, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 11, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 11, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 11, 59] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 11, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst9Second12 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 9, 12] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 9, 12] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 27, 29, 31, 45, 46, 47, 61, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 12, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 12, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 12, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 12, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 12, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 12, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 12, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 12, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 12, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 12, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 12, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 12, 27] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 12, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 12, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 12, 45] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 12, 46] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 12, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 12, 61] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 12, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst9Second13 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 9, 13] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 9, 13] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 27, 29, 31, 47, 61, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 13, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 13, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 13, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 13, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 13, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 13, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 13, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 13, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 13, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 13, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 13, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 13, 27] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 13, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 13, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 13, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 13, 61] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 13, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst9Second14 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 9, 14] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 9, 14] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 27, 29, 31, 47, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 14, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 14, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 14, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 14, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 14, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 14, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 14, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 14, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 14, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 14, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 14, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 14, 27] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 14, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 14, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 14, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 14, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst9Second15 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 9, 15] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 9, 15] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 27, 29, 31, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 15, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 15, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 15, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 15, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 15, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 15, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 15, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 15, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 15, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 15, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 15, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 15, 27] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 15, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 15, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 15, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst9Second27 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 9, 27] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 9, 27] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 27, 29, 31, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 27, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 27, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 27, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 27, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 27, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 27, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 27, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 27, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 27, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 27, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 27, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 27, 27] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 27, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 27, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 27, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst9Second29 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 9, 29] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 9, 29] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 27, 29, 31, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 29, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 29, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 29, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 29, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 29, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 29, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 29, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 29, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 29, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 29, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 29, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 29, 27] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 29, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 29, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 29, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst9Second31 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 9, 31] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 9, 31] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 27, 29, 31] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 31, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 31, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 31, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 31, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 31, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 31, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 31, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 31, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 31, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 31, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 31, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 31, 27] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 31, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 9, 31, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)

theorem lowDim435OriginalLowerFirst9 :
    allNonzeroSuffix 2 [0, 0, 0, 0, 9] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro second present
  have optionsExact : upperChoices [0, 0, 0, 0, 9] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 27, 29, 31] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lowDim435OriginalLowerFirst9Second3
  · exact lowDim435OriginalLowerFirst9Second5
  · exact lowDim435OriginalLowerFirst9Second6
  · exact lowDim435OriginalLowerFirst9Second7
  · exact lowDim435OriginalLowerFirst9Second9
  · exact lowDim435OriginalLowerFirst9Second10
  · exact lowDim435OriginalLowerFirst9Second11
  · exact lowDim435OriginalLowerFirst9Second12
  · exact lowDim435OriginalLowerFirst9Second13
  · exact lowDim435OriginalLowerFirst9Second14
  · exact lowDim435OriginalLowerFirst9Second15
  · exact lowDim435OriginalLowerFirst9Second27
  · exact lowDim435OriginalLowerFirst9Second29
  · exact lowDim435OriginalLowerFirst9Second31

#print axioms lowDim435OriginalLowerFirst9

end FiniteTopology.HighTarget
