module

public import FiniteTopologyR865OrdinaryFour534CanonicalLowerData

@[expose] public section
namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem r865CanonicalLower534Prefix3_28 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 0, 3, 28] r865OrdinaryFour534CanonicalLowerRosterTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro mask allowed
  have options : upperChoices [0, 0, 0, 0, 0, 3, 28] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 93, 94, 95, 127] := by decide +kernel
  rw [options] at allowed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 28, 3]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 28, 5]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 28, 6]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 28, 7]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 28, 9]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 28, 10]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 28, 11]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 28, 12]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 28, 13]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 28, 14]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 28, 15]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 28, 17]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 28, 18]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 28, 19]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 28, 20]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 28, 21]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 28, 22]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 28, 23]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 28, 24]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 28, 25]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 28, 26]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 28, 27]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 28, 28] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 28, 29] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 28, 30]) (n := 0) rfl r865Lower534Permutation0 r865Lower534Permutation0Prefix8 (by decide +kernel)
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 28, 31] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 28, 39] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 28, 43]) (n := 0) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix8 (by decide +kernel)
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 28, 47] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 28, 51]) (n := 0) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 28, 55]) (n := 0) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 28, 59]) (n := 0) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix8 (by decide +kernel)
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 28, 63] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 28, 93] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 28, 94]) (n := 0) rfl r865Lower534Permutation0 r865Lower534Permutation0Prefix8 (by decide +kernel)
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 28, 95] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 28, 127] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel

#print axioms r865CanonicalLower534Prefix3_28

theorem r865CanonicalLower534Prefix3_29 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 0, 3, 29] r865OrdinaryFour534CanonicalLowerRosterTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro mask allowed
  have options : upperChoices [0, 0, 0, 0, 0, 3, 29] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 95, 127] := by decide +kernel
  rw [options] at allowed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 29, 3]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 29, 5]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 29, 6]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 29, 7]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 29, 9]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 29, 10]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 29, 11]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 29, 12]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 29, 13]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 29, 14]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 29, 15]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 29, 17]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 29, 18]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 29, 19]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 29, 20]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 29, 21]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 29, 22]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 29, 23]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 29, 24]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 29, 25]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 29, 26]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 29, 27]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 29, 28]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 29, 29] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 29, 30] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 29, 31] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 29, 39] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 29, 43]) (n := 0) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix8 (by decide +kernel)
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 29, 47] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 29, 51]) (n := 0) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 29, 55]) (n := 0) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 29, 59]) (n := 0) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix8 (by decide +kernel)
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 29, 63] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 29, 95] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 3, 29, 127] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel

#print axioms r865CanonicalLower534Prefix3_29


end FiniteTopology.HighTarget
