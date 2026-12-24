module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim435OriginalLowerRosterWitnesses

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem lowDim435OriginalLowerFirst5Second3 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 5, 3] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 5, 3] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 29, 31, 39, 43, 47, 55, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 3, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 3, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 3, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 3, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 3, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 3, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 3, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 3, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 3, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 3, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 3, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 3, 23] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 3, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 3, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 3, 39] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 3, 43] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 3, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 3, 55] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 3, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst5Second5 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 5, 5] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 5, 5] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 29, 31, 39, 45, 47, 53, 55, 61, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 5, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 5, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 5, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 5, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 5, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 5, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 5, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 5, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 5, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 5, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 5, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 5, 23] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 5, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 5, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 5, 39] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 5, 45] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 5, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 5, 53] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 5, 55] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 5, 61] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 5, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst5Second6 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 5, 6] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 5, 6] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 29, 31, 39, 46, 47, 55, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 6, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 6, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 6, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 6, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 6, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 6, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 6, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 6, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 6, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 6, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 6, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 6, 23] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 6, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 6, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 6, 39] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 6, 46] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 6, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 6, 55] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 6, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst5Second7 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 5, 7] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 5, 7] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 29, 31, 47, 55, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 7, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 7, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 7, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 7, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 7, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 7, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 7, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 7, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 7, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 7, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 7, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 7, 23] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 7, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 7, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 7, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 7, 55] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 7, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst5Second9 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 5, 9] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 5, 9] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 29, 31, 43, 45, 47, 61, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 9, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 9, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 9, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 9, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 9, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 9, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 9, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 9, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 9, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 9, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 9, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 9, 23] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 9, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 9, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 9, 43] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 9, 45] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 9, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 9, 61] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 9, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst5Second10 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 5, 10] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 5, 10] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 29, 31, 43, 46, 47, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 10, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 10, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 10, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 10, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 10, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 10, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 10, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 10, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 10, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 10, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 10, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 10, 23] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 10, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 10, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 10, 43] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 10, 46] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 10, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 10, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst5Second11 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 5, 11] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 5, 11] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 29, 31, 47, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 11, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 11, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 11, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 11, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 11, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 11, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 11, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 11, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 11, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 11, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 11, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 11, 23] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 11, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 11, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 11, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 11, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst5Second12 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 5, 12] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 5, 12] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 29, 31, 45, 46, 47, 61, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 12, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 12, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 12, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 12, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 12, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 12, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 12, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 12, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 12, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 12, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 12, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 12, 23] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 12, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 12, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 12, 45] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 12, 46] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 12, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 12, 61] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 12, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst5Second13 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 5, 13] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 5, 13] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 29, 31, 47, 61, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 13, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 13, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 13, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 13, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 13, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 13, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 13, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 13, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 13, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 13, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 13, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 13, 23] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 13, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 13, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 13, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 13, 61] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 13, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst5Second14 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 5, 14] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 5, 14] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 29, 31, 47, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 14, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 14, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 14, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 14, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 14, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 14, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 14, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 14, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 14, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 14, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 14, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 14, 23] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 14, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 14, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 14, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 14, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst5Second15 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 5, 15] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 5, 15] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 29, 31, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 15, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 15, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 15, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 15, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 15, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 15, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 15, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 15, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 15, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 15, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 15, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 15, 23] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 15, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 15, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 15, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst5Second23 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 5, 23] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 5, 23] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 29, 31, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 23, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 23, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 23, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 23, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 23, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 23, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 23, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 23, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 23, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 23, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 23, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 23, 23] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 23, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 23, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 23, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst5Second29 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 5, 29] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 5, 29] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 29, 31, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 29, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 29, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 29, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 29, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 29, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 29, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 29, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 29, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 29, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 29, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 29, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 29, 23] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 29, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 29, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 29, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst5Second31 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 5, 31] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 5, 31] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 29, 31] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 31, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 31, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 31, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 31, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 31, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 31, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 31, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 31, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 31, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 31, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 31, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 31, 23] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 31, 29] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 5, 31, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)

theorem lowDim435OriginalLowerFirst5 :
    allNonzeroSuffix 2 [0, 0, 0, 0, 5] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro second present
  have optionsExact : upperChoices [0, 0, 0, 0, 5] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 29, 31] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lowDim435OriginalLowerFirst5Second3
  · exact lowDim435OriginalLowerFirst5Second5
  · exact lowDim435OriginalLowerFirst5Second6
  · exact lowDim435OriginalLowerFirst5Second7
  · exact lowDim435OriginalLowerFirst5Second9
  · exact lowDim435OriginalLowerFirst5Second10
  · exact lowDim435OriginalLowerFirst5Second11
  · exact lowDim435OriginalLowerFirst5Second12
  · exact lowDim435OriginalLowerFirst5Second13
  · exact lowDim435OriginalLowerFirst5Second14
  · exact lowDim435OriginalLowerFirst5Second15
  · exact lowDim435OriginalLowerFirst5Second23
  · exact lowDim435OriginalLowerFirst5Second29
  · exact lowDim435OriginalLowerFirst5Second31

#print axioms lowDim435OriginalLowerFirst5

end FiniteTopology.HighTarget
