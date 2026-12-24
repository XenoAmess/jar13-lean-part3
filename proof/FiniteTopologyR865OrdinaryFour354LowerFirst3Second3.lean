module

public import FiniteTopologyR865OrdinaryFour354LowerData

@[expose] public section

namespace FiniteTopology.HighTarget.R865OrdinaryFour354.Lower

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open FiniteTopology.SortedLayerCatalogue FiniteTopology.ObstructionStructure

private theorem after3And3And3And3 : allNonzeroSuffix 1 [0, 0, 0, 3, 3, 3, 3] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 3, 3, 3] = [3, 5, 6, 7, 15, 23, 27, 31, 39, 43, 47, 51, 55, 59, 63, 71, 75, 79, 83, 87, 91, 95, 99, 103, 107, 111, 115, 119, 123, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change test [0, 0, 0, 3, 3, 3, 3, 3] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 3, 3, 5] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm10 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 3, 3, 7] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 3, 3, 15] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 3, 3, 27] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 3, 3, 31] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 3, 3, 59] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 3, 3, 63] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 3, 3, 123] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 3, 3, 127] = true
    decide +kernel

private theorem after3And3And3And5 : allNonzeroSuffix 1 [0, 0, 0, 3, 3, 3, 5] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 3, 3, 5] = [3, 5, 6, 7, 15, 23, 27, 31, 39, 43, 47, 51, 55, 59, 63, 71, 79, 87, 95, 103, 111, 119, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 3, 5, 5] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 3, 5, 6] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 3, 5, 7] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 3, 5, 15] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 3, 5, 27] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 3, 5, 31] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 3, 5, 59] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 3, 5, 63] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 3, 5, 71] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 3, 5, 79] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 3, 5, 95] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 3, 5, 127] = true
    decide +kernel

private theorem after3And3And3And7 : allNonzeroSuffix 1 [0, 0, 0, 3, 3, 3, 7] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 3, 3, 7] = [3, 5, 6, 7, 15, 23, 27, 31, 39, 43, 47, 51, 55, 59, 63, 79, 87, 95, 103, 111, 119, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 3, 7, 7] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 3, 7, 15] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 3, 7, 27] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 3, 7, 31] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 3, 7, 59] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 3, 7, 63] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 3, 7, 79] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 3, 7, 95] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 3, 7, 127] = true
    decide +kernel

private theorem after3And3And3And15 : allNonzeroSuffix 1 [0, 0, 0, 3, 3, 3, 15] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 3, 3, 15] = [3, 5, 6, 7, 15, 23, 27, 31, 39, 43, 47, 51, 55, 59, 63, 95, 111, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 3, 15, 15] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 3, 15, 23] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 3, 15, 27] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 3, 15, 31] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 3, 15, 51] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 3, 15, 55] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 3, 15, 59] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 3, 15, 63] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 3, 15, 95] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 3, 15, 127] = true
    decide +kernel

private theorem after3And3And3And27 : allNonzeroSuffix 1 [0, 0, 0, 3, 3, 3, 27] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 3, 3, 27] = [3, 5, 6, 7, 15, 23, 27, 31, 39, 43, 47, 51, 55, 59, 63, 95, 123, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 3, 27, 27] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 3, 27, 31] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm03 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 3, 27, 43] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 3, 27, 47] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 3, 27, 59] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 3, 27, 63] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 3, 27, 95] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 3, 27, 123] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 3, 27, 127] = true
    decide +kernel

private theorem after3And3And3And31 : allNonzeroSuffix 1 [0, 0, 0, 3, 3, 3, 31] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 3, 3, 31] = [3, 5, 6, 7, 15, 23, 27, 31, 39, 43, 47, 51, 55, 59, 63, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 3, 31, 31] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm03 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm03 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 3, 31, 47] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 3, 31, 59] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 3, 31, 63] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 3, 31, 127] = true
    decide +kernel

private theorem after3And3And3And59 : allNonzeroSuffix 1 [0, 0, 0, 3, 3, 3, 59] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 3, 3, 59] = [3, 5, 6, 7, 15, 23, 27, 31, 39, 43, 47, 51, 55, 59, 63, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 3, 59, 59] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 3, 59, 63] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 3, 59, 127] = true
    decide +kernel

private theorem after3And3And3And63 : allNonzeroSuffix 1 [0, 0, 0, 3, 3, 3, 63] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 3, 3, 63] = [3, 5, 6, 7, 15, 23, 27, 31, 39, 43, 47, 51, 55, 59, 63] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 3, 63, 63] = true
    decide +kernel

private theorem after3And3And3 : allNonzeroSuffix 2 [0, 0, 0, 3, 3, 3] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 3, 3] = [3, 5, 6, 7, 15, 23, 27, 31, 39, 43, 47, 51, 55, 59, 63] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact after3And3And3And3
  · exact after3And3And3And5
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm10 (by decide +kernel) (by decide +kernel)
  · exact after3And3And3And7
  · exact after3And3And3And15
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · exact after3And3And3And27
  · exact after3And3And3And31
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · exact after3And3And3And59
  · exact after3And3And3And63

private theorem after3And3And5And5 : allNonzeroSuffix 1 [0, 0, 0, 3, 3, 5, 5] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 3, 5, 5] = [3, 5, 6, 7, 15, 23, 27, 31, 39, 47, 55, 63, 71, 79, 87, 95, 101, 103, 111, 119, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm09 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 5, 5, 6] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 5, 5, 7] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 5, 5, 15] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 5, 5, 27] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 5, 5, 31] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm09 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 5, 5, 47] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 5, 5, 63] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm09 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm09 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm09 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 5, 5, 127] = true
    decide +kernel

private theorem after3And3And5And6 : allNonzeroSuffix 1 [0, 0, 0, 3, 3, 5, 6] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 3, 5, 6] = [3, 5, 6, 7, 15, 23, 27, 31, 39, 47, 55, 63, 71, 79, 87, 95, 103, 111, 119, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm11 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 5, 6, 7] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 5, 6, 15] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 5, 6, 27] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 5, 6, 31] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 5, 6, 39] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 5, 6, 47] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 5, 6, 63] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm11 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm11 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm11 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 5, 6, 103] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 5, 6, 111] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 5, 6, 127] = true
    decide +kernel

private theorem after3And3And5And7 : allNonzeroSuffix 1 [0, 0, 0, 3, 3, 5, 7] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 3, 5, 7] = [3, 5, 6, 7, 15, 23, 27, 31, 39, 47, 55, 63, 79, 87, 95, 103, 111, 119, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 5, 7, 7] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 5, 7, 15] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 5, 7, 27] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 5, 7, 31] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 5, 7, 39] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 5, 7, 47] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 5, 7, 63] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 5, 7, 79] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 5, 7, 95] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 5, 7, 103] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 5, 7, 111] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 5, 7, 127] = true
    decide +kernel

private theorem after3And3And5And15 : allNonzeroSuffix 1 [0, 0, 0, 3, 3, 5, 15] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 3, 5, 15] = [3, 5, 6, 7, 15, 23, 27, 31, 39, 47, 55, 63, 95, 111, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 5, 15, 15] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 5, 15, 23] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 5, 15, 27] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 5, 15, 31] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 5, 15, 39] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 5, 15, 47] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 5, 15, 55] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 5, 15, 63] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 5, 15, 95] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 5, 15, 111] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 5, 15, 127] = true
    decide +kernel

private theorem after3And3And5And27 : allNonzeroSuffix 1 [0, 0, 0, 3, 3, 5, 27] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 3, 5, 27] = [3, 5, 6, 7, 15, 23, 27, 31, 39, 47, 55, 63, 95, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 5, 27, 27] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 5, 27, 31] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 5, 27, 39] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 5, 27, 47] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 5, 27, 63] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 5, 27, 95] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 5, 27, 127] = true
    decide +kernel

private theorem after3And3And5And31 : allNonzeroSuffix 1 [0, 0, 0, 3, 3, 5, 31] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 3, 5, 31] = [3, 5, 6, 7, 15, 23, 27, 31, 39, 47, 55, 63, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 5, 31, 31] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 5, 31, 39] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 5, 31, 47] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 5, 31, 63] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 5, 31, 127] = true
    decide +kernel

private theorem after3And3And5And39 : allNonzeroSuffix 1 [0, 0, 0, 3, 3, 5, 39] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 3, 5, 39] = [3, 5, 6, 7, 15, 23, 27, 31, 39, 47, 55, 63, 111, 119, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 5, 39, 39] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 5, 39, 47] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 5, 39, 63] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 5, 39, 111] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 5, 39, 127] = true
    decide +kernel

private theorem after3And3And5And47 : allNonzeroSuffix 1 [0, 0, 0, 3, 3, 5, 47] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 3, 5, 47] = [3, 5, 6, 7, 15, 23, 27, 31, 39, 47, 55, 63, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 5, 47, 47] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 5, 47, 55] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 5, 47, 63] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 5, 47, 127] = true
    decide +kernel

private theorem after3And3And5And63 : allNonzeroSuffix 1 [0, 0, 0, 3, 3, 5, 63] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 3, 5, 63] = [3, 5, 6, 7, 15, 23, 27, 31, 39, 47, 55, 63] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 5, 63, 63] = true
    decide +kernel

private theorem after3And3And5 : allNonzeroSuffix 2 [0, 0, 0, 3, 3, 5] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 3, 5] = [3, 5, 6, 7, 15, 23, 27, 31, 39, 47, 55, 63] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact after3And3And5And5
  · exact after3And3And5And6
  · exact after3And3And5And7
  · exact after3And3And5And15
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · exact after3And3And5And27
  · exact after3And3And5And31
  · exact after3And3And5And39
  · exact after3And3And5And47
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · exact after3And3And5And63

private theorem after3And3And7And7 : allNonzeroSuffix 1 [0, 0, 0, 3, 3, 7, 7] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 3, 7, 7] = [3, 5, 6, 7, 15, 23, 27, 31, 47, 55, 63, 79, 87, 95, 103, 111, 119, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 7, 7, 7] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 7, 7, 15] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 7, 7, 27] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 7, 7, 31] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 7, 7, 47] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 7, 7, 63] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 7, 7, 103] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 7, 7, 111] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 7, 7, 127] = true
    decide +kernel

private theorem after3And3And7And15 : allNonzeroSuffix 1 [0, 0, 0, 3, 3, 7, 15] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 3, 7, 15] = [3, 5, 6, 7, 15, 23, 27, 31, 47, 55, 63, 95, 111, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 7, 15, 15] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 7, 15, 23] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 7, 15, 27] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 7, 15, 31] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 7, 15, 47] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 7, 15, 55] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 7, 15, 63] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 7, 15, 95] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 7, 15, 111] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 7, 15, 127] = true
    decide +kernel

private theorem after3And3And7And27 : allNonzeroSuffix 1 [0, 0, 0, 3, 3, 7, 27] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 3, 7, 27] = [3, 5, 6, 7, 15, 23, 27, 31, 47, 55, 63, 95, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 7, 27, 27] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 7, 27, 31] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 7, 27, 47] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 7, 27, 63] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 7, 27, 95] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 7, 27, 127] = true
    decide +kernel

private theorem after3And3And7And31 : allNonzeroSuffix 1 [0, 0, 0, 3, 3, 7, 31] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 3, 7, 31] = [3, 5, 6, 7, 15, 23, 27, 31, 47, 55, 63, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 7, 31, 31] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 7, 31, 47] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 7, 31, 63] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 7, 31, 127] = true
    decide +kernel

private theorem after3And3And7And47 : allNonzeroSuffix 1 [0, 0, 0, 3, 3, 7, 47] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 3, 7, 47] = [3, 5, 6, 7, 15, 23, 27, 31, 47, 55, 63, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 7, 47, 47] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 7, 47, 55] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 7, 47, 63] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 7, 47, 127] = true
    decide +kernel

private theorem after3And3And7And63 : allNonzeroSuffix 1 [0, 0, 0, 3, 3, 7, 63] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 3, 7, 63] = [3, 5, 6, 7, 15, 23, 27, 31, 47, 55, 63] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 7, 63, 63] = true
    decide +kernel

private theorem after3And3And7 : allNonzeroSuffix 2 [0, 0, 0, 3, 3, 7] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 3, 7] = [3, 5, 6, 7, 15, 23, 27, 31, 47, 55, 63] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact after3And3And7And7
  · exact after3And3And7And15
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · exact after3And3And7And27
  · exact after3And3And7And31
  · exact after3And3And7And47
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · exact after3And3And7And63

private theorem after3And3And15And15 : allNonzeroSuffix 1 [0, 0, 0, 3, 3, 15, 15] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 3, 15, 15] = [3, 5, 6, 7, 15, 23, 27, 31, 63, 95, 111, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 15, 15, 15] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 15, 15, 23] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 15, 15, 27] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 15, 15, 31] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 15, 15, 63] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 15, 15, 111] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 15, 15, 127] = true
    decide +kernel

private theorem after3And3And15And23 : allNonzeroSuffix 1 [0, 0, 0, 3, 3, 15, 23] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 3, 15, 23] = [3, 5, 6, 7, 15, 23, 27, 31, 63, 95, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm05 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 15, 23, 27] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 15, 23, 31] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 15, 23, 63] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm05 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 15, 23, 127] = true
    decide +kernel

private theorem after3And3And15And27 : allNonzeroSuffix 1 [0, 0, 0, 3, 3, 15, 27] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 3, 15, 27] = [3, 5, 6, 7, 15, 23, 27, 31, 63, 95, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 15, 27, 27] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 15, 27, 31] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 15, 27, 63] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 15, 27, 95] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 15, 27, 127] = true
    decide +kernel

private theorem after3And3And15And31 : allNonzeroSuffix 1 [0, 0, 0, 3, 3, 15, 31] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 3, 15, 31] = [3, 5, 6, 7, 15, 23, 27, 31, 63, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 15, 31, 31] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 15, 31, 63] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 15, 31, 127] = true
    decide +kernel

private theorem after3And3And15And63 : allNonzeroSuffix 1 [0, 0, 0, 3, 3, 15, 63] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 3, 15, 63] = [3, 5, 6, 7, 15, 23, 27, 31, 63] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 15, 63, 63] = true
    decide +kernel

private theorem after3And3And15 : allNonzeroSuffix 2 [0, 0, 0, 3, 3, 15] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 3, 15] = [3, 5, 6, 7, 15, 23, 27, 31, 63] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact after3And3And15And15
  · exact after3And3And15And23
  · exact after3And3And15And27
  · exact after3And3And15And31
  · exact after3And3And15And63

private theorem after3And3And27And27 : allNonzeroSuffix 1 [0, 0, 0, 3, 3, 27, 27] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 3, 27, 27] = [3, 5, 6, 7, 15, 23, 27, 31, 63, 95, 123, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 27, 27, 27] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 27, 27, 31] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 27, 27, 63] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 27, 27, 123] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 27, 27, 127] = true
    decide +kernel

private theorem after3And3And27And31 : allNonzeroSuffix 1 [0, 0, 0, 3, 3, 27, 31] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 3, 27, 31] = [3, 5, 6, 7, 15, 23, 27, 31, 63, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 27, 31, 31] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 27, 31, 63] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 27, 31, 127] = true
    decide +kernel

private theorem after3And3And27And63 : allNonzeroSuffix 1 [0, 0, 0, 3, 3, 27, 63] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 3, 27, 63] = [3, 5, 6, 7, 15, 23, 27, 31, 63] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 27, 63, 63] = true
    decide +kernel

private theorem after3And3And27 : allNonzeroSuffix 2 [0, 0, 0, 3, 3, 27] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 3, 27] = [3, 5, 6, 7, 15, 23, 27, 31, 63] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact after3And3And27And27
  · exact after3And3And27And31
  · exact after3And3And27And63

private theorem after3And3And31And31 : allNonzeroSuffix 1 [0, 0, 0, 3, 3, 31, 31] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 3, 31, 31] = [3, 5, 6, 7, 15, 23, 27, 31, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 3, 31, 31, 31] = true
    decide +kernel
  · change test [0, 0, 0, 3, 3, 31, 31, 127] = true
    decide +kernel

private theorem after3And3And31 : allNonzeroSuffix 2 [0, 0, 0, 3, 3, 31] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 3, 31] = [3, 5, 6, 7, 15, 23, 27, 31] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact after3And3And31And31

theorem after3And3 : allNonzeroSuffix 3 [0, 0, 0, 3, 3] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 3] = [3, 5, 6, 7, 15, 23, 27, 31] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact after3And3And3
  · exact after3And3And5
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm10 (by decide +kernel) (by decide +kernel)
  · exact after3And3And7
  · exact after3And3And15
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · exact after3And3And27
  · exact after3And3And31


#print axioms after3And3

end FiniteTopology.HighTarget.R865OrdinaryFour354.Lower
