module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim435OriginalLowerRosterWitnesses

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem lowDim435OriginalLowerFirst12Second3 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 12, 3] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 12, 3] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 29, 30, 31, 39, 43, 47, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 3, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 3, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 3, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 3, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 3, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 3, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 3, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 3, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 3, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 3, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 3, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 3, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 3, 30] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 3, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 3, 39] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 3, 43] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 3, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 3, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst12Second5 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 12, 5] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 12, 5] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 29, 30, 31, 39, 45, 47, 61, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 5, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 5, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 5, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 5, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 5, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 5, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 5, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 5, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 5, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 5, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 5, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 5, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 5, 30] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 5, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 5, 39] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 5, 45] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 5, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 5, 61] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 5, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst12Second6 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 12, 6] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 12, 6] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 29, 30, 31, 39, 46, 47, 62, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 6, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 6, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 6, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 6, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 6, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 6, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 6, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 6, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 6, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 6, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 6, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 6, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 6, 30] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 6, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 6, 39] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 6, 46] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 6, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 6, 62] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 6, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst12Second7 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 12, 7] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 12, 7] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 29, 30, 31, 47, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 7, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 7, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 7, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 7, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 7, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 7, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 7, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 7, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 7, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 7, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 7, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 7, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 7, 30] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 7, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 7, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 7, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst12Second9 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 12, 9] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 12, 9] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 29, 30, 31, 43, 45, 47, 61, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 9, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 9, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 9, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 9, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 9, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 9, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 9, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 9, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 9, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 9, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 9, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 9, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 9, 30] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 9, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 9, 43] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 9, 45] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 9, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 9, 61] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 9, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst12Second10 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 12, 10] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 12, 10] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 29, 30, 31, 43, 46, 47, 62, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 10, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 10, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 10, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 10, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 10, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 10, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 10, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 10, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 10, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 10, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 10, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 10, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 10, 30] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 10, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 10, 43] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 10, 46] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 10, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 10, 62] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 10, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst12Second11 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 12, 11] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 12, 11] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 29, 30, 31, 47, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 11, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 11, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 11, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 11, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 11, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 11, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 11, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 11, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 11, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 11, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 11, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 11, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 11, 30] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 11, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 11, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 11, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst12Second12 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 12, 12] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 12, 12] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 29, 30, 31, 45, 46, 47, 60, 61, 62, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 12, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 12, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 12, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 12, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 12, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 12, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 12, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 12, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 12, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 12, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 12, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 12, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 12, 30] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 12, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 12, 45] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 12, 46] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 12, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 12, 60] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 12, 61] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 12, 62] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 12, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst12Second13 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 12, 13] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 12, 13] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 29, 30, 31, 47, 61, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 13, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 13, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 13, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 13, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 13, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 13, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 13, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 13, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 13, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 13, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 13, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 13, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 13, 30] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 13, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 13, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 13, 61] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 13, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst12Second14 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 12, 14] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 12, 14] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 29, 30, 31, 47, 62, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 14, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 14, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 14, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 14, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 14, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 14, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 14, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 14, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 14, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 14, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 14, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 14, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 14, 30] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 14, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 14, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 14, 62] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 14, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst12Second15 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 12, 15] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 12, 15] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 29, 30, 31, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 15, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 15, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 15, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 15, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 15, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 15, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 15, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 15, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 15, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 15, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 15, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 15, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 15, 30] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 15, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 15, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst12Second29 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 12, 29] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 12, 29] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 29, 30, 31, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 29, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 29, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 29, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 29, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 29, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 29, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 29, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 29, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 29, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 29, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 29, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 29, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 29, 30] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 29, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 29, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst12Second30 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 12, 30] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 12, 30] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 29, 30, 31, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 30, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 30, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 30, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 30, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 30, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 30, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 30, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 30, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 30, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 30, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 30, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 30, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 30, 30] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 30, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 30, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst12Second31 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 12, 31] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 12, 31] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 29, 30, 31] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 31, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 31, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 31, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 31, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 31, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 31, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 31, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 31, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 31, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 31, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 31, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 31, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 31, 30] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 12, 31, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)

theorem lowDim435OriginalLowerFirst12 :
    allNonzeroSuffix 2 [0, 0, 0, 0, 12] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro second present
  have optionsExact : upperChoices [0, 0, 0, 0, 12] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 29, 30, 31] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lowDim435OriginalLowerFirst12Second3
  · exact lowDim435OriginalLowerFirst12Second5
  · exact lowDim435OriginalLowerFirst12Second6
  · exact lowDim435OriginalLowerFirst12Second7
  · exact lowDim435OriginalLowerFirst12Second9
  · exact lowDim435OriginalLowerFirst12Second10
  · exact lowDim435OriginalLowerFirst12Second11
  · exact lowDim435OriginalLowerFirst12Second12
  · exact lowDim435OriginalLowerFirst12Second13
  · exact lowDim435OriginalLowerFirst12Second14
  · exact lowDim435OriginalLowerFirst12Second15
  · exact lowDim435OriginalLowerFirst12Second29
  · exact lowDim435OriginalLowerFirst12Second30
  · exact lowDim435OriginalLowerFirst12Second31

#print axioms lowDim435OriginalLowerFirst12

end FiniteTopology.HighTarget
