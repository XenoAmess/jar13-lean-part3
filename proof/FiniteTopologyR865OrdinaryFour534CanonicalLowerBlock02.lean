module

public import FiniteTopologyR865OrdinaryFour534CanonicalLowerData

@[expose] public section
namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem r865CanonicalLower534Prefix3_13 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 0, 3, 13] r865OrdinaryFour534CanonicalLowerRosterTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro mask allowed
  have options : upperChoices [0, 0, 0, 0, 0, 3, 13] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 79, 93, 95, 111, 127] := by decide +kernel
  rw [options] at allowed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 13, 3]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 13, 5]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 13, 6]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 13, 7]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 13, 9]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 13, 10]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 13, 11]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 13, 12]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 13, 13] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 13, 14] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 13, 15] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 13, 17]) (n := 0) rfl r865Lower534Permutation8 r865Lower534Permutation8Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 13, 18]) (n := 0) rfl r865Lower534Permutation8 r865Lower534Permutation8Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 13, 19]) (n := 0) rfl r865Lower534Permutation8 r865Lower534Permutation8Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 13, 20]) (n := 0) rfl r865Lower534Permutation8 r865Lower534Permutation8Prefix8 (by decide +kernel)
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 13, 21] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 13, 22] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 13, 23] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 13, 24]) (n := 0) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 13, 25]) (n := 0) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 13, 26]) (n := 0) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 13, 27]) (n := 0) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix8 (by decide +kernel)
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 13, 28] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 13, 29] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 13, 30] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 13, 31] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 13, 39] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 13, 43]) (n := 0) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix8 (by decide +kernel)
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 13, 47] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 13, 51] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 13, 55] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 13, 59]) (n := 0) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix8 (by decide +kernel)
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 13, 63] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 13, 79] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 13, 93] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 13, 95] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 13, 111] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 13, 127] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel

#print axioms r865CanonicalLower534Prefix3_13

theorem r865CanonicalLower534Prefix3_15 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 0, 3, 15] r865OrdinaryFour534CanonicalLowerRosterTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro mask allowed
  have options : upperChoices [0, 0, 0, 0, 0, 3, 15] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 95, 111, 127] := by decide +kernel
  rw [options] at allowed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 15, 3]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 15, 5]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 15, 6]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 15, 7]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 15, 9]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 15, 10]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 15, 11]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 15, 12]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 15, 13]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 15, 14]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 15, 15] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 15, 17]) (n := 0) rfl r865Lower534Permutation8 r865Lower534Permutation8Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 15, 18]) (n := 0) rfl r865Lower534Permutation8 r865Lower534Permutation8Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 15, 19]) (n := 0) rfl r865Lower534Permutation8 r865Lower534Permutation8Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 15, 20]) (n := 0) rfl r865Lower534Permutation8 r865Lower534Permutation8Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 15, 21]) (n := 0) rfl r865Lower534Permutation8 r865Lower534Permutation8Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 15, 22]) (n := 0) rfl r865Lower534Permutation8 r865Lower534Permutation8Prefix8 (by decide +kernel)
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 15, 23] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 15, 24]) (n := 0) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 15, 25]) (n := 0) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 15, 26]) (n := 0) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 15, 27]) (n := 0) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix8 (by decide +kernel)
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 15, 28] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 15, 29] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 15, 30]) (n := 0) rfl r865Lower534Permutation0 r865Lower534Permutation0Prefix8 (by decide +kernel)
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 15, 31] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 15, 39] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 15, 43]) (n := 0) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix8 (by decide +kernel)
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 15, 47] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 15, 51] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 15, 55] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 15, 59]) (n := 0) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix8 (by decide +kernel)
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 15, 63] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 15, 95] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 15, 111] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 15, 127] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel

#print axioms r865CanonicalLower534Prefix3_15


end FiniteTopology.HighTarget
