module

public import FiniteTopologyR865OrdinaryFour444LowerData

@[expose] public section
namespace FiniteTopology.HighTarget.R865OrdinaryFour444.Lower

open FiniteTopology.SortedLayerCatalogue FiniteTopology.ObstructionStructure
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem after3And5And6 : allNonzeroSuffix 1 [0, 0, 0, 0, 3, 5, 6] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 0, 3, 5, 6] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 39, 45, 47, 55, 63, 71, 78, 79, 87, 95, 103, 111, 119, 127] := by decide +kernel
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
      perm17 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 5, 6, 7] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 6, 9] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm17 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 5, 6, 11] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm14 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm14 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm17 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 5, 6, 15] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 6, 23] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 6, 27] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 6, 31] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm14 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm14 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm14 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 5, 6, 55] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 6, 63] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm17 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm17 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm17 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm17 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm17 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm14 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm14 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 5, 6, 119] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 6, 127] = true
    decide +kernel

private theorem after3And5And7 : allNonzeroSuffix 1 [0, 0, 0, 0, 3, 5, 7] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 0, 3, 5, 7] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 39, 45, 47, 55, 63, 79, 87, 95, 103, 111, 119, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 5, 7, 7] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 7, 9] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 7, 10] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 7, 11] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm14 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm14 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 5, 7, 14] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 7, 15] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 7, 23] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 7, 27] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 7, 31] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm14 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm14 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm14 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 5, 7, 55] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 7, 63] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 7, 79] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 7, 87] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 7, 95] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm14 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm14 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 5, 7, 119] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 7, 127] = true
    decide +kernel

private theorem after3And5And9 : allNonzeroSuffix 1 [0, 0, 0, 0, 3, 5, 9] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 0, 3, 5, 9] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 39, 45, 47, 55, 63, 75, 77, 79, 91, 95, 109, 111, 127] := by decide +kernel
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
      perm06 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm06 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm06 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm14 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm14 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 5, 9, 14] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 9, 15] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 9, 23] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm06 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 5, 9, 31] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm14 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm14 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm14 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 5, 9, 55] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 9, 63] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm06 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm06 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm06 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm06 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm06 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm14 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm14 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 5, 9, 127] = true
    decide +kernel

private theorem after3And5And10 : allNonzeroSuffix 1 [0, 0, 0, 0, 3, 5, 10] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 0, 3, 5, 10] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 39, 45, 47, 55, 63, 75, 78, 79, 91, 95, 111, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      perm18 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm18 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 5, 10, 12] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 10, 13] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm18 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 5, 10, 15] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 10, 23] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm18 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 5, 10, 31] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 10, 39] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 10, 45] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 10, 47] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 10, 55] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 10, 63] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm18 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm18 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm18 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm18 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm18 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 5, 10, 111] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 10, 127] = true
    decide +kernel

private theorem after3And5And11 : allNonzeroSuffix 1 [0, 0, 0, 0, 3, 5, 11] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 0, 3, 5, 11] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 39, 45, 47, 55, 63, 79, 91, 95, 111, 127] := by decide +kernel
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
  · change test [0, 0, 0, 0, 3, 5, 11, 11] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm15 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 5, 11, 13] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 11, 14] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 11, 15] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 11, 23] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 11, 27] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 11, 31] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 11, 39] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 11, 45] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 11, 47] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 11, 55] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 11, 63] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 11, 79] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 11, 91] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 11, 95] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 11, 111] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 11, 127] = true
    decide +kernel

private theorem after3And5And14 : allNonzeroSuffix 1 [0, 0, 0, 0, 3, 5, 14] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 0, 3, 5, 14] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 39, 45, 47, 55, 63, 79, 95, 111, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change test [0, 0, 0, 0, 3, 5, 14, 14] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 14, 15] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 14, 23] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 14, 27] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 14, 31] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm14 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm14 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm14 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 5, 14, 55] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 14, 63] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 14, 79] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 14, 95] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm14 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 5, 14, 127] = true
    decide +kernel

private theorem after3And5And15 : allNonzeroSuffix 1 [0, 0, 0, 0, 3, 5, 15] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 0, 3, 5, 15] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 39, 45, 47, 55, 63, 95, 111, 127] := by decide +kernel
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
  · change test [0, 0, 0, 0, 3, 5, 15, 15] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 15, 23] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 15, 27] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 15, 31] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm14 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm14 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm14 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 5, 15, 55] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 15, 63] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 15, 95] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm14 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 5, 15, 127] = true
    decide +kernel

private theorem after3And5And23 : allNonzeroSuffix 1 [0, 0, 0, 0, 3, 5, 23] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 0, 3, 5, 23] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 39, 45, 47, 55, 63, 95, 119, 127] := by decide +kernel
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
  · change test [0, 0, 0, 0, 3, 5, 23, 23] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 23, 27] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 23, 31] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 23, 39] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 23, 45] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 23, 47] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 23, 55] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 23, 63] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 23, 95] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 23, 119] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 23, 127] = true
    decide +kernel

private theorem after3And5And27 : allNonzeroSuffix 1 [0, 0, 0, 0, 3, 5, 27] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 0, 3, 5, 27] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 39, 45, 47, 55, 63, 95, 127] := by decide +kernel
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
  · change test [0, 0, 0, 0, 3, 5, 27, 27] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 27, 31] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm15 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 5, 27, 45] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 27, 47] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 27, 55] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 27, 63] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 27, 95] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 27, 127] = true
    decide +kernel

private theorem after3And5And31 : allNonzeroSuffix 1 [0, 0, 0, 0, 3, 5, 31] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 0, 3, 5, 31] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 39, 45, 47, 55, 63, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change test [0, 0, 0, 0, 3, 5, 31, 31] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm15 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm15 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 5, 31, 47] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 31, 55] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 31, 63] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 31, 127] = true
    decide +kernel

private theorem after3And5And55 : allNonzeroSuffix 1 [0, 0, 0, 0, 3, 5, 55] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 0, 3, 5, 55] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 39, 45, 47, 55, 63, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change test [0, 0, 0, 0, 3, 5, 55, 55] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 55, 63] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 5, 55, 127] = true
    decide +kernel

private theorem after3And5And63 : allNonzeroSuffix 1 [0, 0, 0, 0, 3, 5, 63] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 0, 3, 5, 63] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 39, 45, 47, 55, 63] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change test [0, 0, 0, 0, 3, 5, 63, 63] = true
    decide +kernel

theorem after3And5 : allNonzeroSuffix 2 [0, 0, 0, 0, 3, 5] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 0, 3, 5] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 39, 45, 47, 55, 63] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm14 (by decide +kernel) (by decide +kernel)
  · exact after3And5And6
  · exact after3And5And7
  · exact after3And5And9
  · exact after3And5And10
  · exact after3And5And11
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm14 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm14 (by decide +kernel) (by decide +kernel)
  · exact after3And5And14
  · exact after3And5And15
  · exact after3And5And23
  · exact after3And5And27
  · exact after3And5And31
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm14 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm14 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm14 (by decide +kernel) (by decide +kernel)
  · exact after3And5And55
  · exact after3And5And63


#print axioms after3And5

end FiniteTopology.HighTarget.R865OrdinaryFour444.Lower
