module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim435OriginalLowerRosterWitnesses

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem lowDim435OriginalLowerFirst7Second3 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 7, 3] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 7, 3] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 31, 39, 43, 47, 55, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 3, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 3, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 3, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 3, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 3, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 3, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 3, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 3, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 3, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 3, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 3, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 3, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 3, 39] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 3, 43] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 3, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 3, 55] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 3, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst7Second5 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 7, 5] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 7, 5] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 31, 39, 45, 47, 55, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 5, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 5, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 5, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 5, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 5, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 5, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 5, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 5, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 5, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 5, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 5, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 5, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 5, 39] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 5, 45] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 5, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 5, 55] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 5, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst7Second6 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 7, 6] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 7, 6] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 31, 39, 46, 47, 55, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 6, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 6, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 6, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 6, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 6, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 6, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 6, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 6, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 6, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 6, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 6, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 6, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 6, 39] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 6, 46] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 6, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 6, 55] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 6, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst7Second7 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 7, 7] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 7, 7] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 31, 47, 55, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 7, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 7, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 7, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 7, 7] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 7, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm009 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 7, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm009 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 7, 11] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 7, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 7, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 7, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 7, 15] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 7, 31] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 7, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 7, 55] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 7, 63] = true
    decide +kernel

private theorem lowDim435OriginalLowerFirst7Second9 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 7, 9] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 7, 9] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 31, 43, 45, 47, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 9, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 9, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 9, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 9, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 9, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 9, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 9, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 9, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 9, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 9, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 9, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 9, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 9, 43] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 9, 45] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 9, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 9, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst7Second10 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 7, 10] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 7, 10] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 31, 43, 46, 47, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 10, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 10, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 10, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 10, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 10, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 10, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 10, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 10, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 10, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 10, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 10, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 10, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 10, 43] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 10, 46] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 10, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 10, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst7Second11 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 7, 11] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 7, 11] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 31, 47, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 11, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 11, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 11, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 11, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 11, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 11, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 11, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 11, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm013 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 11, 13] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 11, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 11, 15] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 11, 31] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 11, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 11, 63] = true
    decide +kernel

private theorem lowDim435OriginalLowerFirst7Second12 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 7, 12] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 7, 12] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 31, 45, 46, 47, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 12, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 12, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 12, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 12, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 12, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 12, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 12, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 12, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 12, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 12, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 12, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 12, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 12, 45] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 12, 46] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 12, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 12, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst7Second13 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 7, 13] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 7, 13] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 31, 47, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 13, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 13, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 13, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 13, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 13, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 13, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 13, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 13, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 13, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 13, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 13, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 13, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 13, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 13, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst7Second14 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 7, 14] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 7, 14] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 31, 47, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 14, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 14, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 14, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 14, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 14, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 14, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 14, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 14, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 14, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 14, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 14, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 14, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 14, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 14, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst7Second15 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 7, 15] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 7, 15] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 31, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 15, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 15, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 15, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 15, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 15, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 15, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 15, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 15, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 15, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 15, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 15, 15] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 15, 31] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 15, 63] = true
    decide +kernel

private theorem lowDim435OriginalLowerFirst7Second31 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 7, 31] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 7, 31] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 31] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 31, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 31, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 31, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 31, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 31, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 31, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 31, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 31, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 31, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 31, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 31, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 7, 31, 31] = true
    decide +kernel

theorem lowDim435OriginalLowerFirst7 :
    allNonzeroSuffix 2 [0, 0, 0, 0, 7] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro second present
  have optionsExact : upperChoices [0, 0, 0, 0, 7] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 31] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lowDim435OriginalLowerFirst7Second3
  · exact lowDim435OriginalLowerFirst7Second5
  · exact lowDim435OriginalLowerFirst7Second6
  · exact lowDim435OriginalLowerFirst7Second7
  · exact lowDim435OriginalLowerFirst7Second9
  · exact lowDim435OriginalLowerFirst7Second10
  · exact lowDim435OriginalLowerFirst7Second11
  · exact lowDim435OriginalLowerFirst7Second12
  · exact lowDim435OriginalLowerFirst7Second13
  · exact lowDim435OriginalLowerFirst7Second14
  · exact lowDim435OriginalLowerFirst7Second15
  · exact lowDim435OriginalLowerFirst7Second31

#print axioms lowDim435OriginalLowerFirst7

end FiniteTopology.HighTarget
