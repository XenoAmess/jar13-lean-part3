module

public import FiniteTopologyR865OrdinaryFour354LowerData

@[expose] public section

namespace FiniteTopology.HighTarget.R865OrdinaryFour354.Lower

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open FiniteTopology.SortedLayerCatalogue FiniteTopology.ObstructionStructure

private theorem after7And7And7And7 : allNonzeroSuffix 1 [0, 0, 0, 7, 7, 7, 7] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 7, 7, 7, 7] = [3, 5, 6, 7, 31, 47, 55, 63, 79, 87, 95, 103, 111, 119, 127] := by decide +kernel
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
  · change test [0, 0, 0, 7, 7, 7, 7, 7] = true
    decide +kernel
  · change test [0, 0, 0, 7, 7, 7, 7, 31] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 7, 7, 7, 7, 63] = true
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
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 7, 7, 7, 7, 127] = true
    decide +kernel

private theorem after7And7And7And31 : allNonzeroSuffix 1 [0, 0, 0, 7, 7, 7, 31] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 7, 7, 7, 31] = [3, 5, 6, 7, 31, 47, 55, 63, 127] := by decide +kernel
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
  · change test [0, 0, 0, 7, 7, 7, 31, 31] = true
    decide +kernel
  · change test [0, 0, 0, 7, 7, 7, 31, 47] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 7, 7, 7, 31, 63] = true
    decide +kernel
  · change test [0, 0, 0, 7, 7, 7, 31, 127] = true
    decide +kernel

private theorem after7And7And7And63 : allNonzeroSuffix 1 [0, 0, 0, 7, 7, 7, 63] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 7, 7, 7, 63] = [3, 5, 6, 7, 31, 47, 55, 63] := by decide +kernel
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
  · change test [0, 0, 0, 7, 7, 7, 63, 63] = true
    decide +kernel

private theorem after7And7And7 : allNonzeroSuffix 2 [0, 0, 0, 7, 7, 7] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 7, 7, 7] = [3, 5, 6, 7, 31, 47, 55, 63] := by decide +kernel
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
  · exact after7And7And7And7
  · exact after7And7And7And31
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm04 (by decide +kernel) (by decide +kernel)
  · exact after7And7And7And63

private theorem after7And7And31And31 : allNonzeroSuffix 1 [0, 0, 0, 7, 7, 31, 31] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 7, 7, 31, 31] = [3, 5, 6, 7, 31, 127] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl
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
  · change test [0, 0, 0, 7, 7, 31, 31, 31] = true
    decide +kernel
  · change test [0, 0, 0, 7, 7, 31, 31, 127] = true
    decide +kernel

private theorem after7And7And31 : allNonzeroSuffix 2 [0, 0, 0, 7, 7, 31] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 7, 7, 31] = [3, 5, 6, 7, 31] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl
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
  · exact after7And7And31And31

theorem after7And7 : allNonzeroSuffix 3 [0, 0, 0, 7, 7] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 7, 7] = [3, 5, 6, 7, 31] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact after7And7And7
  · exact after7And7And31


#print axioms after7And7

end FiniteTopology.HighTarget.R865OrdinaryFour354.Lower
