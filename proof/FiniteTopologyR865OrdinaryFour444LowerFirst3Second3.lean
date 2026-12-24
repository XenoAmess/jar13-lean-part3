module

public import FiniteTopologyR865OrdinaryFour444LowerData

@[expose] public section
namespace FiniteTopology.HighTarget.R865OrdinaryFour444.Lower

open FiniteTopology.SortedLayerCatalogue FiniteTopology.ObstructionStructure
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem after3And3And3 : allNonzeroSuffix 1 [0, 0, 0, 0, 3, 3, 3] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 0, 3, 3, 3] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 39, 43, 47, 51, 55, 59, 63, 71, 75, 79, 83, 87, 91, 95, 99, 103, 107, 111, 115, 119, 123, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change test [0, 0, 0, 0, 3, 3, 3, 3] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 3, 5] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm16 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 3, 7] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 3, 12] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 3, 13] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm16 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 3, 15] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 3, 23] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 3, 31] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 3, 51] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 3, 55] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 3, 63] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 3, 115] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 3, 119] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 3, 127] = true
    decide +kernel

private theorem after3And3And5 : allNonzeroSuffix 1 [0, 0, 0, 0, 3, 3, 5] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 0, 3, 3, 5] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 39, 43, 47, 51, 55, 59, 63, 71, 77, 79, 87, 95, 103, 111, 119, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 5, 5] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 5, 6] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 5, 7] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 5, 9] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 5, 10] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 5, 11] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 5, 12] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 5, 13] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 5, 14] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 5, 15] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 5, 23] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 5, 27] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 5, 31] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 5, 51] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 5, 55] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 5, 59] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 5, 63] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 5, 71] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 5, 77] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 5, 79] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 5, 87] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 5, 95] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 5, 119] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 5, 127] = true
    decide +kernel

private theorem after3And3And7 : allNonzeroSuffix 1 [0, 0, 0, 0, 3, 3, 7] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 0, 3, 3, 7] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 39, 43, 47, 51, 55, 59, 63, 79, 87, 95, 103, 111, 119, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 7, 7] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm05 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm05 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 7, 11] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 7, 12] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 7, 13] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm16 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 7, 15] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 7, 23] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 7, 27] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 7, 31] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 7, 51] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 7, 55] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 7, 59] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 7, 63] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 7, 79] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 7, 87] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 7, 95] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 7, 119] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 7, 127] = true
    decide +kernel

private theorem after3And3And12 : allNonzeroSuffix 1 [0, 0, 0, 0, 3, 3, 12] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 0, 3, 3, 12] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 39, 43, 47, 51, 55, 59, 63, 77, 78, 79, 95, 111, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 12, 12] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 12, 13] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm16 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 12, 15] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 12, 23] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 12, 31] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 12, 51] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 12, 55] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 12, 63] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 12, 77] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm16 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 12, 79] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 12, 95] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 12, 127] = true
    decide +kernel

private theorem after3And3And13 : allNonzeroSuffix 1 [0, 0, 0, 0, 3, 3, 13] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 0, 3, 3, 13] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 39, 43, 47, 51, 55, 59, 63, 79, 95, 111, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 13, 13] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 13, 14] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 13, 15] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 13, 23] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 13, 31] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 13, 51] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 13, 55] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 13, 63] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 13, 79] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 13, 95] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 13, 127] = true
    decide +kernel

private theorem after3And3And15 : allNonzeroSuffix 1 [0, 0, 0, 0, 3, 3, 15] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 0, 3, 3, 15] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 39, 43, 47, 51, 55, 59, 63, 95, 111, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 15, 15] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 15, 23] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 15, 31] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 15, 51] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 15, 55] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 15, 63] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 15, 95] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 15, 127] = true
    decide +kernel

private theorem after3And3And23 : allNonzeroSuffix 1 [0, 0, 0, 0, 3, 3, 23] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 0, 3, 3, 23] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 39, 43, 47, 51, 55, 59, 63, 95, 119, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 23, 23] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 23, 27] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 23, 31] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 23, 39] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 23, 43] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 23, 47] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 23, 51] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 23, 55] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 23, 59] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 23, 63] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 23, 95] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 23, 119] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 23, 127] = true
    decide +kernel

private theorem after3And3And31 : allNonzeroSuffix 1 [0, 0, 0, 0, 3, 3, 31] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 0, 3, 3, 31] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 39, 43, 47, 51, 55, 59, 63, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 31, 31] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm03 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm03 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 31, 47] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 31, 51] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 31, 55] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 31, 63] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 31, 127] = true
    decide +kernel

private theorem after3And3And51 : allNonzeroSuffix 1 [0, 0, 0, 0, 3, 3, 51] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 0, 3, 3, 51] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 39, 43, 47, 51, 55, 59, 63, 119, 123, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 51, 51] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 51, 55] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 51, 63] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 51, 119] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 51, 127] = true
    decide +kernel

private theorem after3And3And55 : allNonzeroSuffix 1 [0, 0, 0, 0, 3, 3, 55] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 0, 3, 3, 55] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 39, 43, 47, 51, 55, 59, 63, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 55, 55] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 55, 59] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 55, 63] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 3, 55, 127] = true
    decide +kernel

private theorem after3And3And63 : allNonzeroSuffix 1 [0, 0, 0, 0, 3, 3, 63] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 0, 3, 3, 63] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 39, 43, 47, 51, 55, 59, 63] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 3, 63, 63] = true
    decide +kernel

theorem after3And3 : allNonzeroSuffix 2 [0, 0, 0, 0, 3, 3] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 0, 3, 3] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 39, 43, 47, 51, 55, 59, 63] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact after3And3And3
  · exact after3And3And5
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm16 (by decide +kernel) (by decide +kernel)
  · exact after3And3And7
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · exact after3And3And12
  · exact after3And3And13
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm16 (by decide +kernel) (by decide +kernel)
  · exact after3And3And15
  · exact after3And3And23
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · exact after3And3And31
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact after3And3And51
  · exact after3And3And55
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · exact after3And3And63


#print axioms after3And3

end FiniteTopology.HighTarget.R865OrdinaryFour444.Lower
