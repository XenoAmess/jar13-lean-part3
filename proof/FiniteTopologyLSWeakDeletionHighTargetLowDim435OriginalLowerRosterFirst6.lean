module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim435OriginalLowerRosterWitnesses

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem lowDim435OriginalLowerFirst6Second3 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 6, 3] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 6, 3] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 30, 31, 39, 43, 47, 55, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 3, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 3, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 3, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 3, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 3, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 3, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 3, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 3, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 3, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 3, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 3, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 3, 23] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 3, 30] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 3, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 3, 39] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 3, 43] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 3, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 3, 55] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 3, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst6Second5 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 6, 5] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 6, 5] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 30, 31, 39, 45, 47, 55, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 5, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 5, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 5, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 5, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 5, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 5, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 5, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 5, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 5, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 5, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 5, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 5, 23] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 5, 30] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 5, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 5, 39] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 5, 45] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 5, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 5, 55] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 5, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst6Second6 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 6, 6] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 6, 6] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 30, 31, 39, 46, 47, 54, 55, 62, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 6, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 6, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 6, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 6, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 6, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm009 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 6, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 6, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 6, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 6, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 6, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 6, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 6, 23] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 6, 30] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 6, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 6, 39] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 6, 46] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 6, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 6, 54] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 6, 55] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 6, 62] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 6, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst6Second7 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 6, 7] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 6, 7] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 30, 31, 47, 55, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 7, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 7, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 7, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 7, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 7, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm009 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 7, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 7, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 7, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 7, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 7, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 7, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 7, 23] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 7, 30] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 7, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 7, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 7, 55] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 7, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst6Second9 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 6, 9] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 6, 9] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 30, 31, 43, 45, 47, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 9, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 9, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 9, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 9, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 9, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 9, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 9, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 9, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 9, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 9, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 9, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 9, 23] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 9, 30] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 9, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 9, 43] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 9, 45] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 9, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 9, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst6Second10 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 6, 10] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 6, 10] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 30, 31, 43, 46, 47, 62, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 10, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 10, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 10, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 10, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 10, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 10, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 10, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 10, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 10, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 10, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 10, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 10, 23] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 10, 30] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 10, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 10, 43] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 10, 46] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 10, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm008 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 10, 62] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 10, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst6Second11 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 6, 11] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 6, 11] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 30, 31, 47, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 11, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 11, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 11, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 11, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 11, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 11, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 11, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 11, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm013 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 11, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 11, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 11, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 11, 23] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 11, 30] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 11, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 11, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 11, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst6Second12 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 6, 12] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 6, 12] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 30, 31, 45, 46, 47, 62, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 12, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 12, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 12, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 12, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 12, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 12, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 12, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 12, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 12, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 12, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 12, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 12, 23] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 12, 30] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 12, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 12, 45] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 12, 46] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 12, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 12, 62] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 12, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst6Second13 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 6, 13] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 6, 13] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 30, 31, 47, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 13, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 13, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 13, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 13, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 13, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 13, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 13, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 13, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 13, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 13, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 13, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 13, 23] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 13, 30] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 13, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 13, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 13, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm012 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst6Second14 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 6, 14] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 6, 14] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 30, 31, 47, 62, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 14, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 14, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 14, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 14, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 14, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 14, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 14, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 14, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 14, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 14, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 14, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 14, 23] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 14, 30] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 14, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 14, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 14, 62] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 14, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst6Second15 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 6, 15] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 6, 15] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 30, 31, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 15, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 15, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 15, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 15, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 15, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 15, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 15, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 15, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 15, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 15, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 15, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 15, 23] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 15, 30] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 15, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 15, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst6Second23 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 6, 23] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 6, 23] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 30, 31, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 23, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 23, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 23, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 23, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 23, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 23, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 23, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 23, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 23, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 23, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 23, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 23, 23] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 23, 30] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 23, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 23, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst6Second30 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 6, 30] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 6, 30] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 30, 31, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 30, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 30, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 30, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 30, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 30, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 30, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 30, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 30, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 30, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 30, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 30, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 30, 23] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 30, 30] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 30, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 30, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst6Second31 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 6, 31] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 6, 31] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 30, 31] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 31, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 31, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 31, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 31, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 31, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 31, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 31, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 31, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 31, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 31, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 31, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 31, 23] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 31, 30] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 6, 31, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)

theorem lowDim435OriginalLowerFirst6 :
    allNonzeroSuffix 2 [0, 0, 0, 0, 6] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro second present
  have optionsExact : upperChoices [0, 0, 0, 0, 6] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 30, 31] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lowDim435OriginalLowerFirst6Second3
  · exact lowDim435OriginalLowerFirst6Second5
  · exact lowDim435OriginalLowerFirst6Second6
  · exact lowDim435OriginalLowerFirst6Second7
  · exact lowDim435OriginalLowerFirst6Second9
  · exact lowDim435OriginalLowerFirst6Second10
  · exact lowDim435OriginalLowerFirst6Second11
  · exact lowDim435OriginalLowerFirst6Second12
  · exact lowDim435OriginalLowerFirst6Second13
  · exact lowDim435OriginalLowerFirst6Second14
  · exact lowDim435OriginalLowerFirst6Second15
  · exact lowDim435OriginalLowerFirst6Second23
  · exact lowDim435OriginalLowerFirst6Second30
  · exact lowDim435OriginalLowerFirst6Second31

#print axioms lowDim435OriginalLowerFirst6

end FiniteTopology.HighTarget
