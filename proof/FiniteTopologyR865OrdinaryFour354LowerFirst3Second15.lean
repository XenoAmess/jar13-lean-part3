module

public import FiniteTopologyR865OrdinaryFour354LowerData

@[expose] public section

namespace FiniteTopology.HighTarget.R865OrdinaryFour354.Lower

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open FiniteTopology.SortedLayerCatalogue FiniteTopology.ObstructionStructure

private theorem after3And15And15And15 : allNonzeroSuffix 1 [0, 0, 0, 3, 15, 15, 15] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 15, 15, 15] = [3, 5, 6, 7, 15, 63, 95, 111, 127] := by decide +kernel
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
  · change test [0, 0, 0, 3, 15, 15, 15, 15] = true
    decide +kernel
  · change test [0, 0, 0, 3, 15, 15, 15, 63] = true
    decide +kernel
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm01 (by decide +kernel) (by decide +kernel)
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 15, 15, 15, 127] = true
    decide +kernel

private theorem after3And15And15And63 : allNonzeroSuffix 1 [0, 0, 0, 3, 15, 15, 63] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 15, 15, 63] = [3, 5, 6, 7, 15, 63] := by decide +kernel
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
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm00 (by decide +kernel) (by decide +kernel)
  · change test [0, 0, 0, 3, 15, 15, 63, 63] = true
    decide +kernel

private theorem after3And15And15 : allNonzeroSuffix 2 [0, 0, 0, 3, 15, 15] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 15, 15] = [3, 5, 6, 7, 15, 63] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact after3And15And15And15
  · exact after3And15And15And63

theorem after3And15 : allNonzeroSuffix 3 [0, 0, 0, 3, 15] test = true := by
  apply FiniteTopology.HighTarget.lowDim435OriginalLowerSuffix_of_choices
  intro mask present
  have options : upperChoices [0, 0, 0, 3, 15] = [3, 5, 6, 7, 15] := by decide +kernel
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
  · exact ordinaryFourLowerSuffix_of_decreasing_prefix (k := 3) (m := 5)
      (roster := roster) (by decide +kernel)
      perm02 (by decide +kernel) (by decide +kernel)
  · exact after3And15And15


#print axioms after3And15

end FiniteTopology.HighTarget.R865OrdinaryFour354.Lower
