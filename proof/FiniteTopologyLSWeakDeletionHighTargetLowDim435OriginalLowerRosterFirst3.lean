module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim435OriginalLowerRosterWitnesses

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem lowDim435OriginalLowerFirst3Second3 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 3, 3] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 3, 3] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 39, 43, 47, 51, 55, 59, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 3, 3] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 3, 5] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 3, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 3, 7] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 3, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 3, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 3, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 3, 12] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 3, 13] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 3, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 3, 15] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 3, 23] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 3, 27] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 3, 31] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 3, 39] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 3, 43] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 3, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 3, 51] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 3, 55] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 3, 59] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 3, 63] = true
    decide +kernel

private theorem lowDim435OriginalLowerFirst3Second5 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 3, 5] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 3, 5] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 39, 45, 47, 55, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 5, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 5, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm014 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 5, 6] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 5, 7] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 5, 9] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 5, 10] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 5, 11] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 5, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm014 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 5, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm014 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 5, 14] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 5, 15] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 5, 23] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 5, 27] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 5, 31] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 5, 39] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm014 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 5, 45] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm014 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 5, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm014 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 5, 55] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 5, 63] = true
    decide +kernel

private theorem lowDim435OriginalLowerFirst3Second6 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 3, 6] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 3, 6] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 39, 46, 47, 55, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 6, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 6, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 6, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 6, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 6, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm007 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 6, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 6, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 6, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 6, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 6, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 6, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 6, 23] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 6, 27] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 6, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 6, 39] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 6, 46] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 6, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 6, 55] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 6, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst3Second7 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 3, 7] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 3, 7] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 47, 55, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 7, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 7, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 7, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 7, 7] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 7, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm007 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 7, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm007 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 7, 11] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 7, 12] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 7, 13] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 7, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 7, 15] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 7, 23] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 7, 27] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 7, 31] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 7, 47] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 7, 55] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 7, 63] = true
    decide +kernel

private theorem lowDim435OriginalLowerFirst3Second9 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 3, 9] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 3, 9] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 43, 45, 47, 59, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 9, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 9, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 9, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 9, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 9, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 9, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 9, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 9, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 9, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 9, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 9, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 9, 23] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 9, 27] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 9, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 9, 43] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 9, 45] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 9, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 9, 59] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 9, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst3Second10 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 3, 10] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 3, 10] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 43, 46, 47, 59, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 10, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 10, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 10, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 10, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 10, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 10, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 10, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 10, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 10, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 10, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 10, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 10, 23] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 10, 27] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 10, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 10, 43] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 10, 46] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 10, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 10, 59] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 10, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst3Second11 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 3, 11] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 3, 11] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 47, 59, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 11, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 11, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 11, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 11, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 11, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 11, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 11, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 11, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 11, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 11, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 11, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 11, 23] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 11, 27] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 11, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 11, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 11, 59] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 11, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst3Second12 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 3, 12] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 3, 12] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 45, 46, 47, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 12, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 12, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 12, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 12, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 12, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 12, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 12, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 12, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm098 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 12, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm098 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 12, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 12, 15] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 12, 23] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 12, 27] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 12, 31] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 12, 45] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm098 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 12, 46] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 12, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm098 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 12, 63] = true
    decide +kernel

private theorem lowDim435OriginalLowerFirst3Second13 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 3, 13] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 3, 13] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 47, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 13, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 13, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 13, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 13, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 13, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 13, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 13, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 13, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 13, 13] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 13, 14] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 13, 15] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 13, 23] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 13, 27] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 13, 31] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 13, 47] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 13, 63] = true
    decide +kernel

private theorem lowDim435OriginalLowerFirst3Second14 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 3, 14] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 3, 14] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 47, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 14, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 14, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 14, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 14, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 14, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 14, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 14, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 14, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 14, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 14, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 14, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 14, 23] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 14, 27] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 14, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 14, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 14, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm036 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst3Second15 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 3, 15] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 3, 15] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 15, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 15, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 15, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 15, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 15, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 15, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 15, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 15, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 15, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 15, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 15, 15] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 15, 23] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 15, 27] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 15, 31] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 15, 63] = true
    decide +kernel

private theorem lowDim435OriginalLowerFirst3Second23 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 3, 23] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 3, 23] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 23, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 23, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 23, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 23, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 23, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 23, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 23, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 23, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 23, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 23, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 23, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 23, 23] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 23, 27] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 23, 31] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 23, 63] = true
    decide +kernel

private theorem lowDim435OriginalLowerFirst3Second27 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 3, 27] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 3, 27] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 27, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 27, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 27, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 27, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 27, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 27, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 27, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 27, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 27, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 27, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 27, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 27, 23] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 27, 27] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 27, 31] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 27, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm006 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst3Second31 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 3, 31] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 3, 31] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 31, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 31, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 31, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 31, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 31, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 31, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 31, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 31, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 31, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 31, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 31, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 31, 23] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 31, 27] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 3, 31, 31] = true
    decide +kernel

theorem lowDim435OriginalLowerFirst3 :
    allNonzeroSuffix 2 [0, 0, 0, 0, 3] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro second present
  have optionsExact : upperChoices [0, 0, 0, 0, 3] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lowDim435OriginalLowerFirst3Second3
  · exact lowDim435OriginalLowerFirst3Second5
  · exact lowDim435OriginalLowerFirst3Second6
  · exact lowDim435OriginalLowerFirst3Second7
  · exact lowDim435OriginalLowerFirst3Second9
  · exact lowDim435OriginalLowerFirst3Second10
  · exact lowDim435OriginalLowerFirst3Second11
  · exact lowDim435OriginalLowerFirst3Second12
  · exact lowDim435OriginalLowerFirst3Second13
  · exact lowDim435OriginalLowerFirst3Second14
  · exact lowDim435OriginalLowerFirst3Second15
  · exact lowDim435OriginalLowerFirst3Second23
  · exact lowDim435OriginalLowerFirst3Second27
  · exact lowDim435OriginalLowerFirst3Second31

#print axioms lowDim435OriginalLowerFirst3

end FiniteTopology.HighTarget
