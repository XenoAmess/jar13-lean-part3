module

public import FiniteTopologyLSWeakDeletionHighTargetLowDim435OriginalLowerRosterWitnesses

@[expose] public section

namespace FiniteTopology.HighTarget

open SortedLayerCatalogue

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem lowDim435OriginalLowerFirst15Second3 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 15, 3] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 15, 3] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 39, 43, 47, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 3, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 3, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 3, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 3, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 3, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 3, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 3, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 3, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 3, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 3, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 3, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 3, 39] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 3, 43] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 3, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 3, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst15Second5 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 15, 5] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 15, 5] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 39, 45, 47, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 5, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 5, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 5, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 5, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 5, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 5, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 5, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 5, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 5, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 5, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 5, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 5, 39] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 5, 45] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 5, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 5, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst15Second6 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 15, 6] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 15, 6] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 39, 46, 47, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 6, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 6, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 6, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 6, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 6, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 6, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 6, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 6, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 6, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 6, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 6, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 6, 39] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 6, 46] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 6, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 6, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst15Second7 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 15, 7] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 15, 7] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 47, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 7, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 7, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 7, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 7, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 7, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 7, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 7, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 7, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 7, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 7, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 7, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 7, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 7, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst15Second9 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 15, 9] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 15, 9] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 43, 45, 47, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 9, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 9, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 9, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 9, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 9, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 9, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 9, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 9, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 9, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 9, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 9, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 9, 43] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 9, 45] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 9, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 9, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst15Second10 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 15, 10] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 15, 10] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 43, 46, 47, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 10, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 10, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 10, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 10, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 10, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 10, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 10, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 10, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 10, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 10, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 10, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 10, 43] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 10, 46] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 10, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 10, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst15Second11 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 15, 11] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 15, 11] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 47, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 11, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 11, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 11, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 11, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 11, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 11, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 11, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 11, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 11, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 11, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 11, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 11, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 11, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst15Second12 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 15, 12] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 15, 12] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 45, 46, 47, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 12, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 12, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 12, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 12, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 12, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 12, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 12, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 12, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 12, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 12, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 12, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 12, 45] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 12, 46] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 12, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 12, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst15Second13 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 15, 13] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 15, 13] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 47, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 13, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 13, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 13, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 13, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 13, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 13, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 13, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 13, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 13, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 13, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 13, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 13, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 13, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst15Second14 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 15, 14] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 15, 14] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 47, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 14, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 14, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 14, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 14, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 14, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 14, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 14, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 14, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 14, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 14, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 14, 15] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 14, 47] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 14, 63] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm002 (by decide +kernel)

private theorem lowDim435OriginalLowerFirst15Second15 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 15, 15] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro last present
  have optionsExact : upperChoices [0, 0, 0, 0, 15, 15] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 63] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 15, 3] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 15, 5] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 15, 6] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 15, 7] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 15, 9] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 15, 10] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 15, 11] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 15, 12] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 15, 13] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 15, 14] = true
    exact lowDim435OriginalLowerTest_of_decreasing lowDim435LowerPerm001 (by decide +kernel)
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 15, 15] = true
    decide +kernel
  · change lowDim435OriginalLowerTest [0, 0, 0, 0, 15, 15, 63] = true
    decide +kernel

theorem lowDim435OriginalLowerFirst15 :
    allNonzeroSuffix 2 [0, 0, 0, 0, 15] lowDim435OriginalLowerTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro second present
  have optionsExact : upperChoices [0, 0, 0, 0, 15] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15] := by decide +kernel
  rw [optionsExact] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lowDim435OriginalLowerFirst15Second3
  · exact lowDim435OriginalLowerFirst15Second5
  · exact lowDim435OriginalLowerFirst15Second6
  · exact lowDim435OriginalLowerFirst15Second7
  · exact lowDim435OriginalLowerFirst15Second9
  · exact lowDim435OriginalLowerFirst15Second10
  · exact lowDim435OriginalLowerFirst15Second11
  · exact lowDim435OriginalLowerFirst15Second12
  · exact lowDim435OriginalLowerFirst15Second13
  · exact lowDim435OriginalLowerFirst15Second14
  · exact lowDim435OriginalLowerFirst15Second15

#print axioms lowDim435OriginalLowerFirst15

end FiniteTopology.HighTarget
