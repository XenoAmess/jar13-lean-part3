module

public import FiniteTopologyR865OrdinaryFour444LowerData

@[expose] public section
namespace FiniteTopology.HighTarget.R865OrdinaryFour444.Lower

open FiniteTopology.SortedLayerCatalogue FiniteTopology.ObstructionStructure
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem after3And7And7 : allNonzeroSuffix 1 [0, 0, 0, 0, 3, 7, 7] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 0, 3, 7, 7] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 47, 55, 63, 79, 87, 95, 103, 111, 119, 127] := by decide +kernel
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
  · change test [0, 0, 0, 0, 3, 7, 7, 7] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm07 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm07 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 7, 7, 11] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 7, 12] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 7, 13] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm16 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 7, 7, 15] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 7, 23] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 7, 27] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 7, 31] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 7, 47] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 7, 55] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 7, 63] = true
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
  · change test [0, 0, 0, 0, 3, 7, 7, 103] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 7, 111] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 7, 119] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 7, 127] = true
    decide +kernel

private theorem after3And7And11 : allNonzeroSuffix 1 [0, 0, 0, 0, 3, 7, 11] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 0, 3, 7, 11] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 47, 55, 63, 79, 91, 95, 111, 127] := by decide +kernel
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
      perm06 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 7, 11, 12] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 11, 13] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm16 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 7, 11, 15] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 11, 23] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm06 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 7, 11, 31] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 11, 47] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 11, 55] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 11, 63] = true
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
  · change test [0, 0, 0, 0, 3, 7, 11, 111] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 11, 127] = true
    decide +kernel

private theorem after3And7And12 : allNonzeroSuffix 1 [0, 0, 0, 0, 3, 7, 12] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 0, 3, 7, 12] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 47, 55, 63, 77, 78, 79, 95, 111, 127] := by decide +kernel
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
      perm21 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 7, 12, 13] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm16 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 7, 12, 15] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 12, 23] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 12, 27] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 12, 31] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 12, 47] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 12, 55] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 12, 63] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 12, 77] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm16 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 0, 3, 7, 12, 79] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 12, 95] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 12, 111] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 12, 127] = true
    decide +kernel

private theorem after3And7And13 : allNonzeroSuffix 1 [0, 0, 0, 0, 3, 7, 13] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 0, 3, 7, 13] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 47, 55, 63, 79, 95, 111, 127] := by decide +kernel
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
  · change test [0, 0, 0, 0, 3, 7, 13, 13] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 13, 14] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 13, 15] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 13, 23] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 13, 27] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 13, 31] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 13, 47] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 13, 55] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 13, 63] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 13, 79] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 13, 95] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 13, 111] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 13, 127] = true
    decide +kernel

private theorem after3And7And15 : allNonzeroSuffix 1 [0, 0, 0, 0, 3, 7, 15] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 0, 3, 7, 15] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 47, 55, 63, 95, 111, 127] := by decide +kernel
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
  · change test [0, 0, 0, 0, 3, 7, 15, 15] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 15, 23] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 15, 27] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 15, 31] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 15, 47] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 15, 55] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 15, 63] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 15, 95] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 15, 111] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 15, 127] = true
    decide +kernel

private theorem after3And7And23 : allNonzeroSuffix 1 [0, 0, 0, 0, 3, 7, 23] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 0, 3, 7, 23] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 47, 55, 63, 95, 119, 127] := by decide +kernel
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
  · change test [0, 0, 0, 0, 3, 7, 23, 23] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 23, 27] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 23, 31] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 23, 47] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 23, 55] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 23, 63] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 23, 95] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 23, 119] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 23, 127] = true
    decide +kernel

private theorem after3And7And27 : allNonzeroSuffix 1 [0, 0, 0, 0, 3, 7, 27] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 0, 3, 7, 27] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 47, 55, 63, 95, 127] := by decide +kernel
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
  · change test [0, 0, 0, 0, 3, 7, 27, 27] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 27, 31] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 27, 47] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 27, 55] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 27, 63] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 27, 95] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 27, 127] = true
    decide +kernel

private theorem after3And7And31 : allNonzeroSuffix 1 [0, 0, 0, 0, 3, 7, 31] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 0, 3, 7, 31] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 47, 55, 63, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change test [0, 0, 0, 0, 3, 7, 31, 31] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 31, 47] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 31, 55] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 31, 63] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 31, 127] = true
    decide +kernel

private theorem after3And7And47 : allNonzeroSuffix 1 [0, 0, 0, 0, 3, 7, 47] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 0, 3, 7, 47] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 47, 55, 63, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change test [0, 0, 0, 0, 3, 7, 47, 47] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 47, 55] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 47, 63] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 47, 127] = true
    decide +kernel

private theorem after3And7And55 : allNonzeroSuffix 1 [0, 0, 0, 0, 3, 7, 55] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 0, 3, 7, 55] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 47, 55, 63, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change test [0, 0, 0, 0, 3, 7, 55, 55] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 55, 63] = true
    decide +kernel
  · change test [0, 0, 0, 0, 3, 7, 55, 127] = true
    decide +kernel

private theorem after3And7And63 : allNonzeroSuffix 1 [0, 0, 0, 0, 3, 7, 63] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 0, 3, 7, 63] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 47, 55, 63] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change test [0, 0, 0, 0, 3, 7, 63, 63] = true
    decide +kernel

theorem after3And7 : allNonzeroSuffix 2 [0, 0, 0, 0, 3, 7] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 0, 3, 7] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 23, 27, 31, 47, 55, 63] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact after3And7And7
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm06 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm06 (by decide +kernel) (by decide +kernel)
  · exact after3And7And11
  · exact after3And7And12
  · exact after3And7And13
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 4) (m := 4)
      (roster := roster) (by decide +kernel)
      perm16 (by decide +kernel) (by decide +kernel)
  · exact after3And7And15
  · exact after3And7And23
  · exact after3And7And27
  · exact after3And7And31
  · exact after3And7And47
  · exact after3And7And55
  · exact after3And7And63


#print axioms after3And7

end FiniteTopology.HighTarget.R865OrdinaryFour444.Lower
