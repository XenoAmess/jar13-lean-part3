module

public import FiniteTopologyR865OrdinaryFour534CanonicalLowerData

@[expose] public section
namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem r865CanonicalLower534Prefix7_47 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 0, 7, 47] r865OrdinaryFour534CanonicalLowerRosterTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro mask allowed
  have options : upperChoices [0, 0, 0, 0, 0, 7, 47] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 47, 55, 63, 127] := by decide +kernel
  rw [options] at allowed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 47, 3]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 47, 5]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 47, 6]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 47, 7]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 47, 9]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 47, 10]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 47, 11]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 47, 12]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 47, 13]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 47, 14]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 47, 15]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 47, 17]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 47, 18]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 47, 19]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 47, 20]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 47, 21]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 47, 22]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 47, 23]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 47, 24]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 47, 25]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 47, 26]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 47, 27]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 47, 28]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 47, 29]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 47, 30]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 47, 31]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 7, 47, 47] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 7, 47, 55] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 7, 47, 63] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 7, 47, 127] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel

#print axioms r865CanonicalLower534Prefix7_47

theorem r865CanonicalLower534Prefix7_63 :
    allNonzeroSuffix 1 [0, 0, 0, 0, 0, 7, 63] r865OrdinaryFour534CanonicalLowerRosterTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro mask allowed
  have options : upperChoices [0, 0, 0, 0, 0, 7, 63] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 47, 55, 63] := by decide +kernel
  rw [options] at allowed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 63, 3]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 63, 5]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 63, 6]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 63, 7]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 63, 9]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 63, 10]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 63, 11]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 63, 12]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 63, 13]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 63, 14]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 63, 15]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 63, 17]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 63, 18]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 63, 19]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 63, 20]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 63, 21]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 63, 22]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 63, 23]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 63, 24]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 63, 25]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 63, 26]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 63, 27]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 63, 28]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 63, 29]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 63, 30]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 63, 31]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 63, 47]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 63, 55]) (n := 0) rfl r865Lower534Permutation4 r865Lower534Permutation4Prefix8 (by decide +kernel)
  · exact show allNonzeroSuffix 0 [0, 0, 0, 0, 0, 7, 63, 63] r865OrdinaryFour534CanonicalLowerRosterTest = true from by decide +kernel

#print axioms r865CanonicalLower534Prefix7_63


end FiniteTopology.HighTarget
