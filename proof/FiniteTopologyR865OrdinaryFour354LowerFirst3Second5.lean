module

public import FiniteTopologyR865OrdinaryFour354LowerData

@[expose] public section

namespace FiniteTopology.HighTarget.R865OrdinaryFour354.Lower

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open FiniteTopology.SortedLayerCatalogue FiniteTopology.ObstructionStructure

private theorem after3And5And6And7 : allNonzeroSuffix 1 [0, 0, 0, 3, 5, 6, 7] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 5, 6, 7] = [3, 5, 6, 7, 15, 23, 31, 39, 47, 55, 63, 79, 87, 95, 103, 111, 119, 127] := by decide +kernel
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
  · change test [0, 0, 0, 3, 5, 6, 7, 7] = true
    decide +kernel
  · change test [0, 0, 0, 3, 5, 6, 7, 15] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm07 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 5, 6, 7, 31] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm12 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm12 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm07 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 5, 6, 7, 63] = true
    decide +kernel
  · change test [0, 0, 0, 3, 5, 6, 7, 79] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm07 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 5, 6, 7, 95] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm12 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm12 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm07 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 5, 6, 7, 127] = true
    decide +kernel

private theorem after3And5And6And15 : allNonzeroSuffix 1 [0, 0, 0, 3, 5, 6, 15] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 5, 6, 15] = [3, 5, 6, 7, 15, 23, 31, 39, 47, 55, 63, 95, 111, 127] := by decide +kernel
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
  · change test [0, 0, 0, 3, 5, 6, 15, 15] = true
    decide +kernel
  · change test [0, 0, 0, 3, 5, 6, 15, 23] = true
    decide +kernel
  · change test [0, 0, 0, 3, 5, 6, 15, 31] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm12 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm12 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 5, 6, 15, 55] = true
    decide +kernel
  · change test [0, 0, 0, 3, 5, 6, 15, 63] = true
    decide +kernel
  · change test [0, 0, 0, 3, 5, 6, 15, 95] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm12 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 5, 6, 15, 127] = true
    decide +kernel

private theorem after3And5And6And31 : allNonzeroSuffix 1 [0, 0, 0, 3, 5, 6, 31] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 5, 6, 31] = [3, 5, 6, 7, 15, 23, 31, 39, 47, 55, 63, 127] := by decide +kernel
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
  · change test [0, 0, 0, 3, 5, 6, 31, 31] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm13 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 5, 6, 31, 47] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm07 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 5, 6, 31, 63] = true
    decide +kernel
  · change test [0, 0, 0, 3, 5, 6, 31, 127] = true
    decide +kernel

private theorem after3And5And6And63 : allNonzeroSuffix 1 [0, 0, 0, 3, 5, 6, 63] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 5, 6, 63] = [3, 5, 6, 7, 15, 23, 31, 39, 47, 55, 63] := by decide +kernel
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
  · change test [0, 0, 0, 3, 5, 6, 63, 63] = true
    decide +kernel

private theorem after3And5And6 : allNonzeroSuffix 2 [0, 0, 0, 3, 5, 6] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 5, 6] = [3, 5, 6, 7, 15, 23, 31, 39, 47, 55, 63] := by decide +kernel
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
      perm12 (by decide +kernel) (by decide +kernel)
  · exact after3And5And6And7
  · exact after3And5And6And15
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm07 (by decide +kernel) (by decide +kernel)
  · exact after3And5And6And31
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm12 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm12 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm07 (by decide +kernel) (by decide +kernel)
  · exact after3And5And6And63

private theorem after3And5And7And7 : allNonzeroSuffix 1 [0, 0, 0, 3, 5, 7, 7] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 5, 7, 7] = [3, 5, 6, 7, 15, 23, 31, 47, 55, 63, 79, 87, 95, 103, 111, 119, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 5, 7, 7, 7] = true
    decide +kernel
  · change test [0, 0, 0, 3, 5, 7, 7, 15] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm07 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 5, 7, 7, 31] = true
    decide +kernel
  · change test [0, 0, 0, 3, 5, 7, 7, 47] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm07 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 5, 7, 7, 63] = true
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
  · change test [0, 0, 0, 3, 5, 7, 7, 103] = true
    decide +kernel
  · change test [0, 0, 0, 3, 5, 7, 7, 111] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm07 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 5, 7, 7, 127] = true
    decide +kernel

private theorem after3And5And7And15 : allNonzeroSuffix 1 [0, 0, 0, 3, 5, 7, 15] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 5, 7, 15] = [3, 5, 6, 7, 15, 23, 31, 47, 55, 63, 95, 111, 127] := by decide +kernel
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
  · change test [0, 0, 0, 3, 5, 7, 15, 15] = true
    decide +kernel
  · change test [0, 0, 0, 3, 5, 7, 15, 23] = true
    decide +kernel
  · change test [0, 0, 0, 3, 5, 7, 15, 31] = true
    decide +kernel
  · change test [0, 0, 0, 3, 5, 7, 15, 47] = true
    decide +kernel
  · change test [0, 0, 0, 3, 5, 7, 15, 55] = true
    decide +kernel
  · change test [0, 0, 0, 3, 5, 7, 15, 63] = true
    decide +kernel
  · change test [0, 0, 0, 3, 5, 7, 15, 95] = true
    decide +kernel
  · change test [0, 0, 0, 3, 5, 7, 15, 111] = true
    decide +kernel
  · change test [0, 0, 0, 3, 5, 7, 15, 127] = true
    decide +kernel

private theorem after3And5And7And31 : allNonzeroSuffix 1 [0, 0, 0, 3, 5, 7, 31] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 5, 7, 31] = [3, 5, 6, 7, 15, 23, 31, 47, 55, 63, 127] := by decide +kernel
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
  · change test [0, 0, 0, 3, 5, 7, 31, 31] = true
    decide +kernel
  · change test [0, 0, 0, 3, 5, 7, 31, 47] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm07 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 5, 7, 31, 63] = true
    decide +kernel
  · change test [0, 0, 0, 3, 5, 7, 31, 127] = true
    decide +kernel

private theorem after3And5And7And47 : allNonzeroSuffix 1 [0, 0, 0, 3, 5, 7, 47] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 5, 7, 47] = [3, 5, 6, 7, 15, 23, 31, 47, 55, 63, 127] := by decide +kernel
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
  · change test [0, 0, 0, 3, 5, 7, 47, 47] = true
    decide +kernel
  · change test [0, 0, 0, 3, 5, 7, 47, 55] = true
    decide +kernel
  · change test [0, 0, 0, 3, 5, 7, 47, 63] = true
    decide +kernel
  · change test [0, 0, 0, 3, 5, 7, 47, 127] = true
    decide +kernel

private theorem after3And5And7And63 : allNonzeroSuffix 1 [0, 0, 0, 3, 5, 7, 63] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 5, 7, 63] = [3, 5, 6, 7, 15, 23, 31, 47, 55, 63] := by decide +kernel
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
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 5, 7, 63, 63] = true
    decide +kernel

private theorem after3And5And7 : allNonzeroSuffix 2 [0, 0, 0, 3, 5, 7] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 5, 7] = [3, 5, 6, 7, 15, 23, 31, 47, 55, 63] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact after3And5And7And7
  · exact after3And5And7And15
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm07 (by decide +kernel) (by decide +kernel)
  · exact after3And5And7And31
  · exact after3And5And7And47
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm07 (by decide +kernel) (by decide +kernel)
  · exact after3And5And7And63

private theorem after3And5And15And15 : allNonzeroSuffix 1 [0, 0, 0, 3, 5, 15, 15] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 5, 15, 15] = [3, 5, 6, 7, 15, 23, 31, 63, 95, 111, 127] := by decide +kernel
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
  · change test [0, 0, 0, 3, 5, 15, 15, 15] = true
    decide +kernel
  · change test [0, 0, 0, 3, 5, 15, 15, 23] = true
    decide +kernel
  · change test [0, 0, 0, 3, 5, 15, 15, 31] = true
    decide +kernel
  · change test [0, 0, 0, 3, 5, 15, 15, 63] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 5, 15, 15, 111] = true
    decide +kernel
  · change test [0, 0, 0, 3, 5, 15, 15, 127] = true
    decide +kernel

private theorem after3And5And15And23 : allNonzeroSuffix 1 [0, 0, 0, 3, 5, 15, 23] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 5, 15, 23] = [3, 5, 6, 7, 15, 23, 31, 63, 95, 127] := by decide +kernel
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
      perm08 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 5, 15, 23, 31] = true
    decide +kernel
  · change test [0, 0, 0, 3, 5, 15, 23, 63] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm08 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 5, 15, 23, 127] = true
    decide +kernel

private theorem after3And5And15And31 : allNonzeroSuffix 1 [0, 0, 0, 3, 5, 15, 31] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 5, 15, 31] = [3, 5, 6, 7, 15, 23, 31, 63, 127] := by decide +kernel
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
  · change test [0, 0, 0, 3, 5, 15, 31, 31] = true
    decide +kernel
  · change test [0, 0, 0, 3, 5, 15, 31, 63] = true
    decide +kernel
  · change test [0, 0, 0, 3, 5, 15, 31, 127] = true
    decide +kernel

private theorem after3And5And15And63 : allNonzeroSuffix 1 [0, 0, 0, 3, 5, 15, 63] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 5, 15, 63] = [3, 5, 6, 7, 15, 23, 31, 63] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change test [0, 0, 0, 3, 5, 15, 63, 63] = true
    decide +kernel

private theorem after3And5And15 : allNonzeroSuffix 2 [0, 0, 0, 3, 5, 15] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 5, 15] = [3, 5, 6, 7, 15, 23, 31, 63] := by decide +kernel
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
  · exact after3And5And15And15
  · exact after3And5And15And23
  · exact after3And5And15And31
  · exact after3And5And15And63

private theorem after3And5And31And31 : allNonzeroSuffix 1 [0, 0, 0, 3, 5, 31, 31] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 5, 31, 31] = [3, 5, 6, 7, 15, 23, 31, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change test [0, 0, 0, 3, 5, 31, 31, 31] = true
    decide +kernel
  · change test [0, 0, 0, 3, 5, 31, 31, 127] = true
    decide +kernel

private theorem after3And5And31 : allNonzeroSuffix 2 [0, 0, 0, 3, 5, 31] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 5, 31] = [3, 5, 6, 7, 15, 23, 31] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact after3And5And31And31

theorem after3And5 : allNonzeroSuffix 3 [0, 0, 0, 3, 5] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 5] = [3, 5, 6, 7, 15, 23, 31] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm07 (by decide +kernel) (by decide +kernel)
  · exact after3And5And6
  · exact after3And5And7
  · exact after3And5And15
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm07 (by decide +kernel) (by decide +kernel)
  · exact after3And5And31


#print axioms after3And5

end FiniteTopology.HighTarget.R865OrdinaryFour354.Lower
