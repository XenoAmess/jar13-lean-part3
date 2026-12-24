module

public import FiniteTopologyR865OrdinaryFour534CanonicalLowerBlock00
public import FiniteTopologyR865OrdinaryFour534CanonicalLowerBlock01
public import FiniteTopologyR865OrdinaryFour534CanonicalLowerBlock02
public import FiniteTopologyR865OrdinaryFour534CanonicalLowerBlock03
public import FiniteTopologyR865OrdinaryFour534CanonicalLowerBlock04
public import FiniteTopologyR865OrdinaryFour534CanonicalLowerBlock05
public import FiniteTopologyR865OrdinaryFour534CanonicalLowerBlock06
public import FiniteTopologyR865OrdinaryFour534CanonicalLowerBlock07
public import FiniteTopologyR865OrdinaryFour534CanonicalLowerBlock08
public import FiniteTopologyR865OrdinaryFour534CanonicalLowerBlock09
public import FiniteTopologyR865OrdinaryFour534CanonicalLowerBlock10
public import FiniteTopologyR865OrdinaryFour534CanonicalLowerBlock11
public import FiniteTopologyR865OrdinaryFour534CanonicalLowerBlock12

@[expose] public section
namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem r865CanonicalLower534Prefix3 :
    allNonzeroSuffix 2 [0, 0, 0, 0, 0, 3] r865OrdinaryFour534CanonicalLowerRosterTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro mask allowed
  have options : upperChoices [0, 0, 0, 0, 0, 3] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63] := by decide +kernel
  rw [options] at allowed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact r865CanonicalLower534Prefix3_3
  · exact r865CanonicalLower534Prefix3_5
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 6]) (n := 1) rfl r865Lower534Permutation0 r865Lower534Permutation0Prefix7 (by decide +kernel)
  · exact r865CanonicalLower534Prefix3_7
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 9]) (n := 1) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 10]) (n := 1) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 11]) (n := 1) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix7 (by decide +kernel)
  · exact r865CanonicalLower534Prefix3_12
  · exact r865CanonicalLower534Prefix3_13
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 14]) (n := 1) rfl r865Lower534Permutation0 r865Lower534Permutation0Prefix7 (by decide +kernel)
  · exact r865CanonicalLower534Prefix3_15
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 17]) (n := 1) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 18]) (n := 1) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 19]) (n := 1) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 20]) (n := 1) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 21]) (n := 1) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 22]) (n := 1) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 23]) (n := 1) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 24]) (n := 1) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 25]) (n := 1) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 26]) (n := 1) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 27]) (n := 1) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix7 (by decide +kernel)
  · exact r865CanonicalLower534Prefix3_28
  · exact r865CanonicalLower534Prefix3_29
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 30]) (n := 1) rfl r865Lower534Permutation0 r865Lower534Permutation0Prefix7 (by decide +kernel)
  · exact r865CanonicalLower534Prefix3_31
  · exact r865CanonicalLower534Prefix3_39
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 43]) (n := 1) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix7 (by decide +kernel)
  · exact r865CanonicalLower534Prefix3_47
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 51]) (n := 1) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 55]) (n := 1) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 3, 59]) (n := 1) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix7 (by decide +kernel)
  · exact r865CanonicalLower534Prefix3_63

#print axioms r865CanonicalLower534Prefix3

theorem r865CanonicalLower534Prefix7 :
    allNonzeroSuffix 2 [0, 0, 0, 0, 0, 7] r865OrdinaryFour534CanonicalLowerRosterTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro mask allowed
  have options : upperChoices [0, 0, 0, 0, 0, 7] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 47, 55, 63] := by decide +kernel
  rw [options] at allowed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 3]) (n := 1) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 5]) (n := 1) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 6]) (n := 1) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix7 (by decide +kernel)
  · exact r865CanonicalLower534Prefix7_7
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 9]) (n := 1) rfl r865Lower534Permutation12 r865Lower534Permutation12Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 10]) (n := 1) rfl r865Lower534Permutation12 r865Lower534Permutation12Prefix7 (by decide +kernel)
  · exact r865CanonicalLower534Prefix7_11
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 12]) (n := 1) rfl r865Lower534Permutation9 r865Lower534Permutation9Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 13]) (n := 1) rfl r865Lower534Permutation9 r865Lower534Permutation9Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 14]) (n := 1) rfl r865Lower534Permutation0 r865Lower534Permutation0Prefix7 (by decide +kernel)
  · exact r865CanonicalLower534Prefix7_15
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 17]) (n := 1) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 18]) (n := 1) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 19]) (n := 1) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 20]) (n := 1) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 21]) (n := 1) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 22]) (n := 1) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 23]) (n := 1) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 24]) (n := 1) rfl r865Lower534Permutation15 r865Lower534Permutation15Prefix7 (by decide +kernel)
  · exact r865CanonicalLower534Prefix7_25
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 26]) (n := 1) rfl r865Lower534Permutation0 r865Lower534Permutation0Prefix7 (by decide +kernel)
  · exact r865CanonicalLower534Prefix7_27
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 28]) (n := 1) rfl r865Lower534Permutation9 r865Lower534Permutation9Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 29]) (n := 1) rfl r865Lower534Permutation9 r865Lower534Permutation9Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 30]) (n := 1) rfl r865Lower534Permutation0 r865Lower534Permutation0Prefix7 (by decide +kernel)
  · exact r865CanonicalLower534Prefix7_31
  · exact r865CanonicalLower534Prefix7_47
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 7, 55]) (n := 1) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix7 (by decide +kernel)
  · exact r865CanonicalLower534Prefix7_63

#print axioms r865CanonicalLower534Prefix7

theorem r865CanonicalLower534Prefix15 :
    allNonzeroSuffix 2 [0, 0, 0, 0, 0, 15] r865OrdinaryFour534CanonicalLowerRosterTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro mask allowed
  have options : upperChoices [0, 0, 0, 0, 0, 15] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 63] := by decide +kernel
  rw [options] at allowed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 15, 3]) (n := 1) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 15, 5]) (n := 1) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 15, 6]) (n := 1) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 15, 7]) (n := 1) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 15, 9]) (n := 1) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 15, 10]) (n := 1) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 15, 11]) (n := 1) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 15, 12]) (n := 1) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 15, 13]) (n := 1) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 15, 14]) (n := 1) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix7 (by decide +kernel)
  · exact r865CanonicalLower534Prefix15_15
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 15, 17]) (n := 1) rfl r865Lower534Permutation17 r865Lower534Permutation17Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 15, 18]) (n := 1) rfl r865Lower534Permutation17 r865Lower534Permutation17Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 15, 19]) (n := 1) rfl r865Lower534Permutation17 r865Lower534Permutation17Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 15, 20]) (n := 1) rfl r865Lower534Permutation17 r865Lower534Permutation17Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 15, 21]) (n := 1) rfl r865Lower534Permutation17 r865Lower534Permutation17Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 15, 22]) (n := 1) rfl r865Lower534Permutation17 r865Lower534Permutation17Prefix7 (by decide +kernel)
  · exact r865CanonicalLower534Prefix15_23
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 15, 24]) (n := 1) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 15, 25]) (n := 1) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 15, 26]) (n := 1) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 15, 27]) (n := 1) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 15, 28]) (n := 1) rfl r865Lower534Permutation9 r865Lower534Permutation9Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 15, 29]) (n := 1) rfl r865Lower534Permutation9 r865Lower534Permutation9Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 15, 30]) (n := 1) rfl r865Lower534Permutation0 r865Lower534Permutation0Prefix7 (by decide +kernel)
  · exact r865CanonicalLower534Prefix15_31
  · exact r865CanonicalLower534Prefix15_63

#print axioms r865CanonicalLower534Prefix15

theorem r865CanonicalLower534Prefix31 :
    allNonzeroSuffix 2 [0, 0, 0, 0, 0, 31] r865OrdinaryFour534CanonicalLowerRosterTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro mask allowed
  have options : upperChoices [0, 0, 0, 0, 0, 31] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] := by decide +kernel
  rw [options] at allowed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 31, 3]) (n := 1) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 31, 5]) (n := 1) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 31, 6]) (n := 1) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 31, 7]) (n := 1) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 31, 9]) (n := 1) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 31, 10]) (n := 1) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 31, 11]) (n := 1) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 31, 12]) (n := 1) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 31, 13]) (n := 1) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 31, 14]) (n := 1) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 31, 15]) (n := 1) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 31, 17]) (n := 1) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 31, 18]) (n := 1) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 31, 19]) (n := 1) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 31, 20]) (n := 1) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 31, 21]) (n := 1) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 31, 22]) (n := 1) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 31, 23]) (n := 1) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 31, 24]) (n := 1) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 31, 25]) (n := 1) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 31, 26]) (n := 1) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 31, 27]) (n := 1) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 31, 28]) (n := 1) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 31, 29]) (n := 1) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix7 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 31, 30]) (n := 1) rfl r865Lower534Permutation3 r865Lower534Permutation3Prefix7 (by decide +kernel)
  · exact r865CanonicalLower534Prefix31_31

#print axioms r865CanonicalLower534Prefix31

theorem r865OrdinaryFour534CanonicalLowerRoster_checked :
    allNonzeroSuffix 3 [0, 0, 0, 0, 0] r865OrdinaryFour534CanonicalLowerRosterTest = true := by
  apply lowDim435OriginalLowerSuffix_of_choices
  intro mask allowed
  have options : upperChoices [0, 0, 0, 0, 0] = [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] := by decide +kernel
  rw [options] at allowed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact r865CanonicalLower534Prefix3
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 5]) (n := 2) rfl r865Lower534Permutation9 r865Lower534Permutation9Prefix6 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 6]) (n := 2) rfl r865Lower534Permutation0 r865Lower534Permutation0Prefix6 (by decide +kernel)
  · exact r865CanonicalLower534Prefix7
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 9]) (n := 2) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix6 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 10]) (n := 2) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix6 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 11]) (n := 2) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix6 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 12]) (n := 2) rfl r865Lower534Permutation9 r865Lower534Permutation9Prefix6 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 13]) (n := 2) rfl r865Lower534Permutation9 r865Lower534Permutation9Prefix6 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 14]) (n := 2) rfl r865Lower534Permutation0 r865Lower534Permutation0Prefix6 (by decide +kernel)
  · exact r865CanonicalLower534Prefix15
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 17]) (n := 2) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix6 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 18]) (n := 2) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix6 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 19]) (n := 2) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix6 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 20]) (n := 2) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix6 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 21]) (n := 2) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix6 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 22]) (n := 2) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix6 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 23]) (n := 2) rfl r865Lower534Permutation2 r865Lower534Permutation2Prefix6 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 24]) (n := 2) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix6 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 25]) (n := 2) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix6 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 26]) (n := 2) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix6 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 27]) (n := 2) rfl r865Lower534Permutation1 r865Lower534Permutation1Prefix6 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 28]) (n := 2) rfl r865Lower534Permutation9 r865Lower534Permutation9Prefix6 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 29]) (n := 2) rfl r865Lower534Permutation9 r865Lower534Permutation9Prefix6 (by decide +kernel)
  · exact r865OrdinaryFour534CanonicalLowerPrefixRejected (head := [0, 0, 0, 0, 0, 30]) (n := 2) rfl r865Lower534Permutation0 r865Lower534Permutation0Prefix6 (by decide +kernel)
  · exact r865CanonicalLower534Prefix31

#print axioms r865OrdinaryFour534CanonicalLowerRoster_checked


end FiniteTopology.HighTarget
