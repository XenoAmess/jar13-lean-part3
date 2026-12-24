module

public import FiniteTopologyR865OrdinaryFour534CanonicalLowerData

@[expose] public section
namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem r865CanonicalLower534Prefix3_3 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 0, 3, 3] r865OrdinaryFour534CanonicalLowerRosterTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro mask allowed
  have options : upperChoices [0, 0, 0, 0, 0, 3, 3] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 71, 75, 79, 83, 87, 91, 95, 99, 103, 107, 111, 115, 119, 123, 127] := by decide +kernel
  rw [options] at allowed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 3, 3] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 3, 5] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 3, 6]) (n := 0) rfl r865Lower534Permutation0 r865Lower534Permutation0Prefix8 (by decide +kernel)
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 3, 7] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 3, 9]) (n := 0) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 3, 10]) (n := 0) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 3, 11]) (n := 0) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix8 (by decide +kernel)
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 3, 12] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 3, 13] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 3, 14]) (n := 0) rfl r865Lower534Permutation0 r865Lower534Permutation0Prefix8 (by decide +kernel)
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 3, 15] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 3, 17]) (n := 0) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 3, 18]) (n := 0) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 3, 19]) (n := 0) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 3, 20]) (n := 0) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 3, 21]) (n := 0) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 3, 22]) (n := 0) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 3, 23]) (n := 0) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 3, 24]) (n := 0) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 3, 25]) (n := 0) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 3, 26]) (n := 0) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 3, 27]) (n := 0) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix8 (by decide +kernel)
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 3, 28] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 3, 29] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 3, 30]) (n := 0) rfl r865Lower534Permutation0 r865Lower534Permutation0Prefix8 (by decide +kernel)
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 3, 31] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 3, 39] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 3, 43]) (n := 0) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix8 (by decide +kernel)
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 3, 47] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 3, 51]) (n := 0) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 3, 55]) (n := 0) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 3, 59]) (n := 0) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix8 (by decide +kernel)
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 3, 63] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 3, 71]) (n := 0) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 3, 75]) (n := 0) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 3, 79]) (n := 0) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 3, 83]) (n := 0) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 3, 87]) (n := 0) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 3, 91]) (n := 0) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 3, 95]) (n := 0) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix8 (by decide +kernel)
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 3, 99] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 3, 103] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 3, 107]) (n := 0) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix8 (by decide +kernel)
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 3, 111] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 3, 115]) (n := 0) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 3, 119]) (n := 0) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 3, 123]) (n := 0) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix8 (by decide +kernel)
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 3, 127] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel

#print axioms r865CanonicalLower534Prefix3_3

theorem r865CanonicalLower534Prefix3_5 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 0, 3, 5] r865OrdinaryFour534CanonicalLowerRosterTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro mask allowed
  have options : upperChoices [0, 0, 0, 0, 0, 3, 5] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 71, 77, 79, 85, 87, 93, 95, 103, 111, 119, 127] := by decide +kernel
  rw [options] at allowed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 5, 3]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 5, 5]) (n := 0) rfl r865Lower534Permutation5 r865Lower534Permutation5Prefix8 (by decide +kernel)
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 5, 6] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 5, 7] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 5, 9] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 5, 10] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 5, 11] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 5, 12]) (n := 0) rfl r865Lower534Permutation5 r865Lower534Permutation5Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 5, 13]) (n := 0) rfl r865Lower534Permutation5 r865Lower534Permutation5Prefix8 (by decide +kernel)
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 5, 14] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 5, 15] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 5, 17]) (n := 0) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 5, 18]) (n := 0) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 5, 19]) (n := 0) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 5, 20]) (n := 0) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 5, 21]) (n := 0) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 5, 22]) (n := 0) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 5, 23]) (n := 0) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix8 (by decide +kernel)
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 5, 24] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 5, 25] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 5, 26] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 5, 27] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 5, 28]) (n := 0) rfl r865Lower534Permutation5 r865Lower534Permutation5Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 5, 29]) (n := 0) rfl r865Lower534Permutation5 r865Lower534Permutation5Prefix8 (by decide +kernel)
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 5, 30] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 5, 31] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 5, 39] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 5, 43] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 5, 47] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 5, 51]) (n := 0) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 5, 55]) (n := 0) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix8 (by decide +kernel)
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 5, 59] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 5, 63] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 5, 71]) (n := 0) rfl r865Lower534Permutation5 r865Lower534Permutation5Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 5, 77]) (n := 0) rfl r865Lower534Permutation5 r865Lower534Permutation5Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 5, 79]) (n := 0) rfl r865Lower534Permutation5 r865Lower534Permutation5Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 5, 85]) (n := 0) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 5, 87]) (n := 0) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 5, 93]) (n := 0) rfl r865Lower534Permutation5 r865Lower534Permutation5Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 5, 95]) (n := 0) rfl r865Lower534Permutation5 r865Lower534Permutation5Prefix8 (by decide +kernel)
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 5, 103] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 5, 111] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 5, 119]) (n := 0) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix8 (by decide +kernel)
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 5, 127] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel

#print axioms r865CanonicalLower534Prefix3_5


end FiniteTopology.HighTarget
