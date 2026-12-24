module

public import FiniteTopologyLSWeakDeletionSortedLayerSupportedUpperFibre
public import FiniteTopologyLSWeakDeletionHighTargetLowDimensionalPairGraph
public import FiniteTopologyLSWeakDeletionSortedLayerUpperMaskList
public import FiniteTopologyLSWeakDeletionSortedLayerPrunedMixedSupport
public import FiniteTopologyLSWeakDeletionCheckedRankPrefixGate
public import Batteries.Tactic.OpenPrivate
import all FiniteTopologyLSWeakDeletionHighTargetLowDim534PilotScreenedFirstPair

@[expose] public section
namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 32768

open private scanFilteredLast_mono from FiniteTopologyLSWeakDeletionHighTargetLowDim534PilotScreenedFirstPair

def FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Lower : Rows := [0, 0, 0, 0, 0, 3, 3, 111]

def FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Options : List Nat := [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 71, 75, 79, 83, 87, 91, 95, 99, 103, 107, 111, 115, 119, 123, 127, 255]

def FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache : Array Bool := #[false, true, true, false, true, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Options_eq : upperChoices FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Lower = FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Options := by
  decide +kernel

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache_eq : commonCache FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Lower = FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache := by
  decide +kernel

def FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Following (options : List Nat) (chosen : Nat) : List Nat :=
  options.filter fun later => decide (chosen ≤ later) && compatible FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache chosen later

def FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After (prior : Rows) : List Nat :=
  prior.foldl FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Following FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Options

def FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check (upper : Rows) : Bool :=
  !(twiceCovered 8 (upper.foldl addCoverage (0,0))) ||
    let above := transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Lower ++ upper)
    !(noPrincipalUpperList 12 above) || lowDimensionalPairPartitionCheck 2 12 above

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache_eq
#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Options_eq

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second3 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [3, 3]) [3, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 3]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second7 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [3, 7]) [7, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 7]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second11 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [3, 11]) [11, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 11]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second12 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [3, 12]) [12, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 12]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [3, 15]) [15, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second19 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [3, 19]) [19, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second20 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [3, 20]) [20, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 20]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [3, 23]) [23, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second24 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [3, 24]) [24, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 24]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [3, 27]) [27, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [3, 28]) [28, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [3, 31]) [31, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [3, 39]) [39, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [3, 43]) [43, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [3, 47]) [47, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [3, 51]) [51, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [3, 55]) [55, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [3, 59]) [59, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [3, 63]) [63, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second71 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [3, 71]) [71, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second75 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [3, 75]) [75, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [3, 79]) [79, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second83 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [3, 83]) [83, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second87 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [3, 87]) [87, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second91 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [3, 91]) [91, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [3, 95]) [95, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second99 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [3, 99]) [99, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 99]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second103 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [3, 103]) [103, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second107 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [3, 107]) [107, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [3, 111]) [111, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second115 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [3, 115]) [115, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [3, 119]) [119, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [3, 123]) [123, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [3, 127]) [127, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [3, 255]) [255, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [3]) [3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [3] = [3, 7, 11, 12, 15, 19, 20, 23, 24, 27, 28, 31, 39, 43, 47, 51, 55, 59, 63, 71, 75, 79, 83, 87, 91, 95, 99, 103, 107, 111, 115, 119, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second3
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second7
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second11
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second12
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second20
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second24
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second99
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second5 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [5, 5]) [5, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 5]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second7 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [5, 7]) [7, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 7]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second10 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [5, 10]) [10, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 10]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second13 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [5, 13]) [13, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 13]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [5, 15]) [15, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second18 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [5, 18]) [18, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 18]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second21 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [5, 21]) [21, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [5, 23]) [23, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second24 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [5, 24]) [24, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 24]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [5, 26]) [26, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [5, 29]) [29, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [5, 31]) [31, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [5, 39]) [39, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [5, 47]) [47, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [5, 55]) [55, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [5, 63]) [63, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second71 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [5, 71]) [71, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [5, 79]) [79, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second87 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [5, 87]) [87, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [5, 95]) [95, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second103 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [5, 103]) [103, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [5, 111]) [111, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [5, 119]) [119, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [5, 127]) [127, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [5, 255]) [255, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [5]) [5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [5] = [5, 7, 10, 13, 15, 18, 21, 23, 24, 26, 29, 31, 39, 47, 55, 63, 71, 79, 87, 95, 103, 111, 119, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second5
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second7
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second10
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second13
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second18
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second24
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second6 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [6, 6]) [6, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 6]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second7 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [6, 7]) [7, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 7]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second9 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [6, 9]) [9, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 9]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second14 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [6, 14]) [14, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 14]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [6, 15]) [15, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second17 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [6, 17]) [17, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 17]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [6, 22]) [22, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [6, 23]) [23, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second24 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [6, 24]) [24, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 24]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [6, 25]) [25, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [6, 30]) [30, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [6, 31]) [31, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [6, 39]) [39, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [6, 47]) [47, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [6, 55]) [55, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [6, 63]) [63, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second71 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [6, 71]) [71, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [6, 79]) [79, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second87 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [6, 87]) [87, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [6, 95]) [95, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second103 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [6, 103]) [103, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [6, 111]) [111, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [6, 119]) [119, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [6, 127]) [127, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [6, 255]) [255, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [6]) [6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [6] = [6, 7, 9, 14, 15, 17, 22, 23, 24, 25, 30, 31, 39, 47, 55, 63, 71, 79, 87, 95, 103, 111, 119, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second6
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second7
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second9
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second14
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second17
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second24
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second7 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [7, 7]) [7, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 7]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second11 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [7, 11]) [11, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 11]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second13 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [7, 13]) [13, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 13]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second14 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [7, 14]) [14, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 14]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [7, 15]) [15, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second19 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [7, 19]) [19, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second21 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [7, 21]) [21, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [7, 22]) [22, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [7, 23]) [23, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second24 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [7, 24]) [24, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 24]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [7, 27]) [27, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [7, 29]) [29, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [7, 30]) [30, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [7, 31]) [31, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [7, 39]) [39, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [7, 43]) [43, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [7, 47]) [47, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [7, 51]) [51, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [7, 55]) [55, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [7, 59]) [59, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [7, 63]) [63, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second71 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [7, 71]) [71, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second75 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [7, 75]) [75, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [7, 79]) [79, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second83 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [7, 83]) [83, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second87 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [7, 87]) [87, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second91 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [7, 91]) [91, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [7, 95]) [95, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second99 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [7, 99]) [99, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 99]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second103 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [7, 103]) [103, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second107 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [7, 107]) [107, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [7, 111]) [111, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second115 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [7, 115]) [115, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [7, 119]) [119, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [7, 123]) [123, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [7, 127]) [127, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [7, 255]) [255, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [7]) [7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [7] = [7, 11, 13, 14, 15, 19, 21, 22, 23, 24, 27, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 71, 75, 79, 83, 87, 91, 95, 99, 103, 107, 111, 115, 119, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second7
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second11
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second13
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second14
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second24
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second99
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second9 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [9, 9]) [9, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 9]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second11 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [9, 11]) [11, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 11]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second13 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [9, 13]) [13, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 13]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [9, 15]) [15, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second18 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [9, 18]) [18, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 18]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second20 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [9, 20]) [20, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 20]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [9, 22]) [22, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [9, 25]) [25, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [9, 27]) [27, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [9, 29]) [29, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [9, 31]) [31, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [9, 43]) [43, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [9, 47]) [47, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [9, 59]) [59, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [9, 63]) [63, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second75 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [9, 75]) [75, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [9, 79]) [79, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second91 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [9, 91]) [91, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [9, 95]) [95, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second107 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [9, 107]) [107, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [9, 111]) [111, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [9, 123]) [123, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [9, 127]) [127, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [9, 255]) [255, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [9]) [9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [9] = [9, 11, 13, 15, 18, 20, 22, 25, 27, 29, 31, 43, 47, 59, 63, 75, 79, 91, 95, 107, 111, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second9
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second11
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second13
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second18
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second20
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second10 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [10, 10]) [10, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 10]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second11 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [10, 11]) [11, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 11]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second14 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [10, 14]) [14, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 14]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [10, 15]) [15, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second17 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [10, 17]) [17, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 17]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second20 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [10, 20]) [20, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 20]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second21 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [10, 21]) [21, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [10, 26]) [26, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [10, 27]) [27, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [10, 30]) [30, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [10, 31]) [31, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [10, 43]) [43, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [10, 47]) [47, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [10, 59]) [59, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [10, 63]) [63, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second75 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [10, 75]) [75, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [10, 79]) [79, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second91 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [10, 91]) [91, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [10, 95]) [95, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second107 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [10, 107]) [107, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [10, 111]) [111, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [10, 123]) [123, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [10, 127]) [127, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [10, 255]) [255, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [10]) [10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [10] = [10, 11, 14, 15, 17, 20, 21, 26, 27, 30, 31, 43, 47, 59, 63, 75, 79, 91, 95, 107, 111, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second10
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second11
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second14
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second17
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second20
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second11 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [11, 11]) [11, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 11]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second13 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [11, 13]) [13, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 13]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second14 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [11, 14]) [14, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 14]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [11, 15]) [15, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second19 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [11, 19]) [19, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second20 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [11, 20]) [20, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 20]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [11, 23]) [23, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [11, 25]) [25, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [11, 26]) [26, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [11, 27]) [27, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [11, 29]) [29, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [11, 30]) [30, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [11, 31]) [31, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [11, 39]) [39, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [11, 43]) [43, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [11, 47]) [47, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [11, 51]) [51, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [11, 55]) [55, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [11, 59]) [59, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [11, 63]) [63, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second71 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [11, 71]) [71, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second75 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [11, 75]) [75, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [11, 79]) [79, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second83 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [11, 83]) [83, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second87 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [11, 87]) [87, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second91 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [11, 91]) [91, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [11, 95]) [95, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second99 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [11, 99]) [99, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 99]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second103 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [11, 103]) [103, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second107 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [11, 107]) [107, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [11, 111]) [111, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second115 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [11, 115]) [115, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [11, 119]) [119, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [11, 123]) [123, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [11, 127]) [127, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [11, 255]) [255, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [11]) [11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [11] = [11, 13, 14, 15, 19, 20, 23, 25, 26, 27, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 71, 75, 79, 83, 87, 91, 95, 99, 103, 107, 111, 115, 119, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second11
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second13
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second14
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second20
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second99
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second12 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [12, 12]) [12, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 12]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second13 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [12, 13]) [13, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 13]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second14 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [12, 14]) [14, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 14]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [12, 15]) [15, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second17 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [12, 17]) [17, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 17]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second18 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [12, 18]) [18, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 18]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second19 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [12, 19]) [19, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [12, 28]) [28, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [12, 29]) [29, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [12, 30]) [30, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [12, 31]) [31, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [12, 47]) [47, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [12, 51]) [51, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [12, 63]) [63, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [12, 79]) [79, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second83 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [12, 83]) [83, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [12, 95]) [95, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second99 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [12, 99]) [99, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 99]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [12, 111]) [111, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second115 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [12, 115]) [115, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [12, 127]) [127, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [12, 255]) [255, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [12]) [12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [12] = [12, 13, 14, 15, 17, 18, 19, 28, 29, 30, 31, 47, 51, 63, 79, 83, 95, 99, 111, 115, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second12
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second13
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second14
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second17
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second18
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second99
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second13 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [13, 13]) [13, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 13]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second14 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [13, 14]) [14, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 14]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [13, 15]) [15, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second18 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [13, 18]) [18, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 18]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second21 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [13, 21]) [21, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [13, 23]) [23, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [13, 25]) [25, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [13, 27]) [27, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [13, 28]) [28, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [13, 29]) [29, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [13, 30]) [30, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [13, 31]) [31, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [13, 39]) [39, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [13, 43]) [43, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [13, 47]) [47, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [13, 55]) [55, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [13, 59]) [59, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [13, 63]) [63, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second71 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [13, 71]) [71, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second75 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [13, 75]) [75, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [13, 79]) [79, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second87 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [13, 87]) [87, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second91 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [13, 91]) [91, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [13, 95]) [95, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second103 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [13, 103]) [103, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second107 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [13, 107]) [107, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [13, 111]) [111, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [13, 119]) [119, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [13, 123]) [123, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [13, 127]) [127, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [13, 255]) [255, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [13]) [13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [13] = [13, 14, 15, 18, 21, 23, 25, 27, 28, 29, 30, 31, 39, 43, 47, 55, 59, 63, 71, 75, 79, 87, 91, 95, 103, 107, 111, 119, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second13
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second14
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second18
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second14 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [14, 14]) [14, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 14]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [14, 15]) [15, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second17 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [14, 17]) [17, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 17]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [14, 22]) [22, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [14, 23]) [23, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [14, 26]) [26, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [14, 27]) [27, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [14, 28]) [28, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [14, 29]) [29, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [14, 30]) [30, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [14, 31]) [31, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [14, 39]) [39, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [14, 43]) [43, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [14, 47]) [47, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [14, 55]) [55, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [14, 59]) [59, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [14, 63]) [63, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second71 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [14, 71]) [71, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second75 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [14, 75]) [75, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [14, 79]) [79, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second87 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [14, 87]) [87, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second91 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [14, 91]) [91, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [14, 95]) [95, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second103 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [14, 103]) [103, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second107 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [14, 107]) [107, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [14, 111]) [111, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [14, 119]) [119, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [14, 123]) [123, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [14, 127]) [127, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [14, 255]) [255, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [14]) [14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [14] = [14, 15, 17, 22, 23, 26, 27, 28, 29, 30, 31, 39, 43, 47, 55, 59, 63, 71, 75, 79, 87, 91, 95, 103, 107, 111, 119, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second14
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second17
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [15, 15]) [15, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second19 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [15, 19]) [19, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second21 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [15, 21]) [21, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [15, 22]) [22, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [15, 23]) [23, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [15, 25]) [25, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [15, 26]) [26, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [15, 27]) [27, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [15, 28]) [28, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [15, 29]) [29, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [15, 30]) [30, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [15, 31]) [31, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [15, 39]) [39, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [15, 43]) [43, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [15, 47]) [47, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [15, 51]) [51, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [15, 55]) [55, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [15, 59]) [59, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [15, 63]) [63, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second71 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [15, 71]) [71, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second75 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [15, 75]) [75, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [15, 79]) [79, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second83 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [15, 83]) [83, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second87 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [15, 87]) [87, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second91 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [15, 91]) [91, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [15, 95]) [95, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second99 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [15, 99]) [99, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 99]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second103 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [15, 103]) [103, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second107 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [15, 107]) [107, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [15, 111]) [111, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second115 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [15, 115]) [115, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [15, 119]) [119, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [15, 123]) [123, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [15, 127]) [127, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [15, 255]) [255, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [15]) [15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [15] = [15, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 71, 75, 79, 83, 87, 91, 95, 99, 103, 107, 111, 115, 119, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second99
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second17 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [17, 17]) [17, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 17]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second19 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [17, 19]) [19, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second21 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [17, 21]) [21, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [17, 23]) [23, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [17, 25]) [25, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [17, 27]) [27, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [17, 29]) [29, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [17, 31]) [31, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [17, 51]) [51, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [17, 55]) [55, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [17, 59]) [59, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [17, 63]) [63, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second83 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [17, 83]) [83, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second87 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [17, 87]) [87, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second91 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [17, 91]) [91, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [17, 95]) [95, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second115 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [17, 115]) [115, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [17, 119]) [119, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [17, 123]) [123, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [17, 127]) [127, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [17, 255]) [255, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [17]) [17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [17] = [17, 19, 21, 23, 25, 27, 29, 31, 51, 55, 59, 63, 83, 87, 91, 95, 115, 119, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second17
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second18 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [18, 18]) [18, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 18]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second19 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [18, 19]) [19, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [18, 22]) [22, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [18, 23]) [23, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [18, 26]) [26, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [18, 27]) [27, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [18, 30]) [30, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [18, 31]) [31, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [18, 51]) [51, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [18, 55]) [55, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [18, 59]) [59, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [18, 63]) [63, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second83 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [18, 83]) [83, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second87 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [18, 87]) [87, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second91 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [18, 91]) [91, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [18, 95]) [95, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second115 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [18, 115]) [115, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [18, 119]) [119, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [18, 123]) [123, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [18, 127]) [127, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [18, 255]) [255, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [18]) [18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [18] = [18, 19, 22, 23, 26, 27, 30, 31, 51, 55, 59, 63, 83, 87, 91, 95, 115, 119, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second18
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second19 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [19, 19]) [19, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second21 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [19, 21]) [21, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [19, 22]) [22, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [19, 23]) [23, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [19, 25]) [25, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [19, 26]) [26, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [19, 27]) [27, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [19, 29]) [29, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [19, 30]) [30, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [19, 31]) [31, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [19, 39]) [39, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [19, 43]) [43, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [19, 47]) [47, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [19, 51]) [51, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [19, 55]) [55, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [19, 59]) [59, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [19, 63]) [63, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second71 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [19, 71]) [71, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second75 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [19, 75]) [75, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [19, 79]) [79, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second83 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [19, 83]) [83, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second87 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [19, 87]) [87, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second91 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [19, 91]) [91, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [19, 95]) [95, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second99 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [19, 99]) [99, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 99]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second103 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [19, 103]) [103, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second107 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [19, 107]) [107, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [19, 111]) [111, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second115 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [19, 115]) [115, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [19, 119]) [119, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [19, 123]) [123, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [19, 127]) [127, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [19, 255]) [255, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [19]) [19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [19] = [19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 71, 75, 79, 83, 87, 91, 95, 99, 103, 107, 111, 115, 119, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second99
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Second20 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [20, 20]) [20, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 20]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Second21 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [20, 21]) [21, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [20, 22]) [22, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [20, 23]) [23, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [20, 28]) [28, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [20, 29]) [29, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [20, 30]) [30, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [20, 31]) [31, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [20, 43]) [43, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [20, 55]) [55, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [20, 63]) [63, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Second75 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [20, 75]) [75, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Second87 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [20, 87]) [87, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [20, 95]) [95, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Second99 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [20, 99]) [99, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 99]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Second107 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [20, 107]) [107, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [20, 119]) [119, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [20, 127]) [127, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [20, 255]) [255, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [20]) [20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [20] = [20, 21, 22, 23, 28, 29, 30, 31, 43, 55, 63, 75, 87, 95, 99, 107, 119, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Second20
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Second99
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second21 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [21, 21]) [21, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [21, 22]) [22, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [21, 23]) [23, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [21, 25]) [25, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [21, 27]) [27, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [21, 28]) [28, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [21, 29]) [29, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [21, 30]) [30, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [21, 31]) [31, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [21, 39]) [39, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [21, 47]) [47, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [21, 51]) [51, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [21, 55]) [55, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [21, 59]) [59, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [21, 63]) [63, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second71 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [21, 71]) [71, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [21, 79]) [79, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second83 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [21, 83]) [83, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second87 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [21, 87]) [87, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second91 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [21, 91]) [91, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [21, 95]) [95, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second103 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [21, 103]) [103, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [21, 111]) [111, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second115 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [21, 115]) [115, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [21, 119]) [119, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [21, 123]) [123, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [21, 127]) [127, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [21, 255]) [255, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [21]) [21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [21] = [21, 22, 23, 25, 27, 28, 29, 30, 31, 39, 47, 51, 55, 59, 63, 71, 79, 83, 87, 91, 95, 103, 111, 115, 119, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [22, 22]) [22, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [22, 23]) [23, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [22, 26]) [26, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [22, 27]) [27, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [22, 28]) [28, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [22, 29]) [29, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [22, 30]) [30, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [22, 31]) [31, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [22, 39]) [39, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [22, 47]) [47, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [22, 51]) [51, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [22, 55]) [55, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [22, 59]) [59, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [22, 63]) [63, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second71 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [22, 71]) [71, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [22, 79]) [79, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second83 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [22, 83]) [83, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second87 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [22, 87]) [87, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second91 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [22, 91]) [91, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [22, 95]) [95, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second103 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [22, 103]) [103, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [22, 111]) [111, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second115 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [22, 115]) [115, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [22, 119]) [119, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [22, 123]) [123, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [22, 127]) [127, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [22, 255]) [255, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [22]) [22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [22] = [22, 23, 26, 27, 28, 29, 30, 31, 39, 47, 51, 55, 59, 63, 71, 79, 83, 87, 91, 95, 103, 111, 115, 119, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [23, 23]) [23, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [23, 25]) [25, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [23, 26]) [26, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [23, 27]) [27, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [23, 28]) [28, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [23, 29]) [29, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [23, 30]) [30, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [23, 31]) [31, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [23, 39]) [39, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [23, 43]) [43, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [23, 47]) [47, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [23, 51]) [51, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [23, 55]) [55, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [23, 59]) [59, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [23, 63]) [63, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second71 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [23, 71]) [71, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second75 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [23, 75]) [75, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [23, 79]) [79, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second83 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [23, 83]) [83, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second87 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [23, 87]) [87, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second91 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [23, 91]) [91, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [23, 95]) [95, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second99 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [23, 99]) [99, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 99]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second103 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [23, 103]) [103, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second107 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [23, 107]) [107, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [23, 111]) [111, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second115 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [23, 115]) [115, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [23, 119]) [119, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [23, 123]) [123, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [23, 127]) [127, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [23, 255]) [255, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [23]) [23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [23] = [23, 25, 26, 27, 28, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 71, 75, 79, 83, 87, 91, 95, 99, 103, 107, 111, 115, 119, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second99
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Second24 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [24, 24]) [24, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 24]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [24, 25]) [25, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [24, 26]) [26, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [24, 27]) [27, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [24, 28]) [28, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [24, 29]) [29, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [24, 30]) [30, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [24, 31]) [31, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [24, 39]) [39, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [24, 59]) [59, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [24, 63]) [63, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Second71 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [24, 71]) [71, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Second91 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [24, 91]) [91, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [24, 95]) [95, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Second99 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [24, 99]) [99, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 99]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Second103 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [24, 103]) [103, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [24, 123]) [123, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [24, 127]) [127, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [24, 255]) [255, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [24]) [24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [24] = [24, 25, 26, 27, 28, 29, 30, 31, 39, 59, 63, 71, 91, 95, 99, 103, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Second24
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Second99
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [25, 25]) [25, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [25, 26]) [26, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [25, 27]) [27, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [25, 28]) [28, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [25, 29]) [29, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [25, 30]) [30, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [25, 31]) [31, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [25, 43]) [43, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [25, 47]) [47, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [25, 51]) [51, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [25, 55]) [55, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [25, 59]) [59, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [25, 63]) [63, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second75 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [25, 75]) [75, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [25, 79]) [79, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second83 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [25, 83]) [83, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second87 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [25, 87]) [87, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second91 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [25, 91]) [91, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [25, 95]) [95, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second107 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [25, 107]) [107, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [25, 111]) [111, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second115 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [25, 115]) [115, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [25, 119]) [119, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [25, 123]) [123, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [25, 127]) [127, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [25, 255]) [255, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [25]) [25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [25] = [25, 26, 27, 28, 29, 30, 31, 43, 47, 51, 55, 59, 63, 75, 79, 83, 87, 91, 95, 107, 111, 115, 119, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [26, 26]) [26, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [26, 27]) [27, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [26, 28]) [28, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [26, 29]) [29, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [26, 30]) [30, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [26, 31]) [31, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [26, 43]) [43, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [26, 47]) [47, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [26, 51]) [51, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [26, 55]) [55, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [26, 59]) [59, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [26, 63]) [63, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second75 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [26, 75]) [75, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [26, 79]) [79, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second83 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [26, 83]) [83, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second87 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [26, 87]) [87, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second91 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [26, 91]) [91, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [26, 95]) [95, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second107 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [26, 107]) [107, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [26, 111]) [111, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second115 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [26, 115]) [115, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [26, 119]) [119, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [26, 123]) [123, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [26, 127]) [127, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [26, 255]) [255, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [26]) [26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [26] = [26, 27, 28, 29, 30, 31, 43, 47, 51, 55, 59, 63, 75, 79, 83, 87, 91, 95, 107, 111, 115, 119, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [27, 27]) [27, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [27, 28]) [28, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [27, 29]) [29, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [27, 30]) [30, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [27, 31]) [31, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [27, 39]) [39, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [27, 43]) [43, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [27, 47]) [47, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [27, 51]) [51, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [27, 55]) [55, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [27, 59]) [59, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [27, 63]) [63, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second71 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [27, 71]) [71, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second75 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [27, 75]) [75, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [27, 79]) [79, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second83 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [27, 83]) [83, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second87 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [27, 87]) [87, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second91 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [27, 91]) [91, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [27, 95]) [95, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second99 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [27, 99]) [99, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 99]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second103 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [27, 103]) [103, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second107 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [27, 107]) [107, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [27, 111]) [111, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second115 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [27, 115]) [115, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [27, 119]) [119, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [27, 123]) [123, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [27, 127]) [127, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [27, 255]) [255, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [27]) [27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [27] = [27, 28, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 71, 75, 79, 83, 87, 91, 95, 99, 103, 107, 111, 115, 119, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second99
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First28Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [28, 28]) [28, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First28Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [28, 29]) [29, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First28Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [28, 30]) [30, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First28Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [28, 31]) [31, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First28Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [28, 47]) [47, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First28Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [28, 55]) [55, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First28Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [28, 59]) [59, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First28Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [28, 63]) [63, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First28Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [28, 79]) [79, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First28Second87 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [28, 87]) [87, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First28Second91 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [28, 91]) [91, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First28Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [28, 95]) [95, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First28Second99 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [28, 99]) [99, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 99]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First28Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [28, 111]) [111, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First28Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [28, 119]) [119, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First28Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [28, 123]) [123, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First28Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [28, 127]) [127, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First28Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [28, 255]) [255, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First28Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [28]) [28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [28] = [28, 29, 30, 31, 47, 55, 59, 63, 79, 87, 91, 95, 99, 111, 119, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First28Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First28Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First28Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First28Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First28Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First28Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First28Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First28Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First28Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First28Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First28Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First28Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First28Second99
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First28Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First28Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First28Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First28Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First28Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First28Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [29, 29]) [29, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [29, 30]) [30, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [29, 31]) [31, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [29, 39]) [39, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [29, 43]) [43, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [29, 47]) [47, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [29, 51]) [51, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [29, 55]) [55, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [29, 59]) [59, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [29, 63]) [63, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second71 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [29, 71]) [71, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second75 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [29, 75]) [75, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [29, 79]) [79, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second83 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [29, 83]) [83, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second87 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [29, 87]) [87, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second91 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [29, 91]) [91, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [29, 95]) [95, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second103 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [29, 103]) [103, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second107 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [29, 107]) [107, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [29, 111]) [111, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second115 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [29, 115]) [115, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [29, 119]) [119, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [29, 123]) [123, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [29, 127]) [127, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [29, 255]) [255, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [29]) [29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [29] = [29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 71, 75, 79, 83, 87, 91, 95, 103, 107, 111, 115, 119, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [30, 30]) [30, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [30, 31]) [31, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [30, 39]) [39, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [30, 43]) [43, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [30, 47]) [47, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [30, 51]) [51, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [30, 55]) [55, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [30, 59]) [59, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [30, 63]) [63, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second71 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [30, 71]) [71, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second75 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [30, 75]) [75, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [30, 79]) [79, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second83 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [30, 83]) [83, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second87 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [30, 87]) [87, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second91 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [30, 91]) [91, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [30, 95]) [95, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second103 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [30, 103]) [103, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second107 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [30, 107]) [107, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [30, 111]) [111, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second115 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [30, 115]) [115, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [30, 119]) [119, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [30, 123]) [123, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [30, 127]) [127, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [30, 255]) [255, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [30]) [30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [30] = [30, 31, 39, 43, 47, 51, 55, 59, 63, 71, 75, 79, 83, 87, 91, 95, 103, 107, 111, 115, 119, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [31, 31]) [31, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [31, 39]) [39, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [31, 43]) [43, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [31, 47]) [47, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [31, 51]) [51, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [31, 55]) [55, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [31, 59]) [59, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [31, 63]) [63, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second71 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [31, 71]) [71, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second75 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [31, 75]) [75, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [31, 79]) [79, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second83 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [31, 83]) [83, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second87 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [31, 87]) [87, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second91 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [31, 91]) [91, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [31, 95]) [95, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second99 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [31, 99]) [99, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 99]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second103 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [31, 103]) [103, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second107 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [31, 107]) [107, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [31, 111]) [111, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second115 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [31, 115]) [115, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [31, 119]) [119, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [31, 123]) [123, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [31, 127]) [127, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [31, 255]) [255, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [31]) [31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [31] = [31, 39, 43, 47, 51, 55, 59, 63, 71, 75, 79, 83, 87, 91, 95, 99, 103, 107, 111, 115, 119, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second99
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First39Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [39, 39]) [39, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First39Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [39, 47]) [47, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First39Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [39, 55]) [55, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First39Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [39, 63]) [63, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First39Second71 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [39, 71]) [71, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First39Second75 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [39, 75]) [75, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First39Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [39, 79]) [79, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First39Second83 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [39, 83]) [83, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First39Second87 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [39, 87]) [87, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First39Second91 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [39, 91]) [91, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First39Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [39, 95]) [95, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First39Second103 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [39, 103]) [103, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First39Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [39, 111]) [111, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First39Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [39, 119]) [119, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First39Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [39, 127]) [127, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First39Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [39, 255]) [255, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First39Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [39]) [39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [39] = [39, 47, 55, 63, 71, 75, 79, 83, 87, 91, 95, 103, 111, 119, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First39Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First39Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First39Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First39Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First39Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First39Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First39Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First39Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First39Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First39Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First39Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First39Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First39Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First39Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First39Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First39Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First39Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First43Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [43, 43]) [43, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First43Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [43, 47]) [47, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First43Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [43, 59]) [59, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First43Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [43, 63]) [63, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First43Second71 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [43, 71]) [71, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First43Second75 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [43, 75]) [75, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First43Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [43, 79]) [79, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First43Second83 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [43, 83]) [83, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First43Second87 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [43, 87]) [87, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First43Second91 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [43, 91]) [91, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First43Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [43, 95]) [95, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First43Second107 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [43, 107]) [107, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First43Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [43, 111]) [111, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First43Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [43, 123]) [123, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First43Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [43, 127]) [127, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First43Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [43, 255]) [255, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First43Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [43]) [43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [43] = [43, 47, 59, 63, 71, 75, 79, 83, 87, 91, 95, 107, 111, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First43Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First43Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First43Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First43Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First43Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First43Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First43Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First43Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First43Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First43Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First43Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First43Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First43Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First43Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First43Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First43Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First43Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First47Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [47, 47]) [47, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First47Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [47, 55]) [55, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First47Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [47, 59]) [59, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First47Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [47, 63]) [63, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First47Second71 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [47, 71]) [71, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First47Second75 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [47, 75]) [75, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First47Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [47, 79]) [79, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First47Second83 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [47, 83]) [83, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First47Second87 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [47, 87]) [87, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First47Second91 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [47, 91]) [91, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First47Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [47, 95]) [95, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First47Second103 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [47, 103]) [103, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First47Second107 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [47, 107]) [107, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First47Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [47, 111]) [111, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First47Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [47, 119]) [119, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First47Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [47, 123]) [123, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First47Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [47, 127]) [127, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First47Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [47, 255]) [255, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First47Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [47]) [47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [47] = [47, 55, 59, 63, 71, 75, 79, 83, 87, 91, 95, 103, 107, 111, 119, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First47Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First47Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First47Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First47Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First47Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First47Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First47Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First47Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First47Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First47Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First47Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First47Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First47Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First47Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First47Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First47Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First47Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First47Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First47Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First51Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [51, 51]) [51, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First51Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [51, 55]) [55, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First51Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [51, 59]) [59, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First51Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [51, 63]) [63, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First51Second71 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [51, 71]) [71, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First51Second75 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [51, 75]) [75, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First51Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [51, 79]) [79, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First51Second83 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [51, 83]) [83, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First51Second87 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [51, 87]) [87, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First51Second91 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [51, 91]) [91, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First51Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [51, 95]) [95, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First51Second115 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [51, 115]) [115, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First51Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [51, 119]) [119, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First51Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [51, 123]) [123, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First51Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [51, 127]) [127, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First51Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [51, 255]) [255, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First51Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [51]) [51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [51] = [51, 55, 59, 63, 71, 75, 79, 83, 87, 91, 95, 115, 119, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First51Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First51Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First51Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First51Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First51Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First51Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First51Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First51Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First51Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First51Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First51Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First51Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First51Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First51Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First51Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First51Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First51Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First55Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [55, 55]) [55, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First55Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [55, 59]) [59, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First55Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [55, 63]) [63, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First55Second71 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [55, 71]) [71, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First55Second75 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [55, 75]) [75, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First55Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [55, 79]) [79, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First55Second83 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [55, 83]) [83, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First55Second87 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [55, 87]) [87, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First55Second91 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [55, 91]) [91, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First55Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [55, 95]) [95, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First55Second103 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [55, 103]) [103, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First55Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [55, 111]) [111, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First55Second115 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [55, 115]) [115, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First55Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [55, 119]) [119, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First55Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [55, 123]) [123, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First55Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [55, 127]) [127, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First55Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [55, 255]) [255, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First55Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [55]) [55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [55] = [55, 59, 63, 71, 75, 79, 83, 87, 91, 95, 103, 111, 115, 119, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First55Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First55Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First55Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First55Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First55Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First55Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First55Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First55Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First55Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First55Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First55Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First55Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First55Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First55Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First55Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First55Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First55Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First55Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First59Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [59, 59]) [59, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First59Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [59, 63]) [63, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First59Second71 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [59, 71]) [71, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First59Second75 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [59, 75]) [75, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First59Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [59, 79]) [79, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First59Second83 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [59, 83]) [83, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First59Second87 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [59, 87]) [87, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First59Second91 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [59, 91]) [91, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First59Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [59, 95]) [95, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First59Second107 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [59, 107]) [107, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First59Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [59, 111]) [111, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First59Second115 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [59, 115]) [115, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First59Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [59, 119]) [119, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First59Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [59, 123]) [123, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First59Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [59, 127]) [127, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First59Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [59, 255]) [255, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First59Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [59]) [59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [59] = [59, 63, 71, 75, 79, 83, 87, 91, 95, 107, 111, 115, 119, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First59Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First59Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First59Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First59Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First59Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First59Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First59Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First59Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First59Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First59Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First59Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First59Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First59Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First59Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First59Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First59Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First59Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First63Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [63, 63]) [63, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First63Second71 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [63, 71]) [71, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First63Second75 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [63, 75]) [75, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First63Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [63, 79]) [79, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First63Second83 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [63, 83]) [83, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First63Second87 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [63, 87]) [87, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First63Second91 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [63, 91]) [91, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First63Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [63, 95]) [95, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First63Second103 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [63, 103]) [103, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First63Second107 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [63, 107]) [107, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First63Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [63, 111]) [111, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First63Second115 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [63, 115]) [115, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First63Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [63, 119]) [119, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First63Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [63, 123]) [123, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First63Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [63, 127]) [127, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First63Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [63, 255]) [255, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First63Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [63]) [63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [63] = [63, 71, 75, 79, 83, 87, 91, 95, 103, 107, 111, 115, 119, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First63Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First63Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First63Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First63Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First63Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First63Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First63Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First63Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First63Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First63Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First63Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First63Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First63Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First63Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First63Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First63Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First63Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First71Second71 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [71, 71]) [71, 71] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [71, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First71Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [71, 79]) [79, 71] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [71, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First71Second87 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [71, 87]) [87, 71] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [71, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First71Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [71, 95]) [95, 71] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [71, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First71Second103 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [71, 103]) [103, 71] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [71, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First71Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [71, 111]) [111, 71] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [71, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First71Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [71, 119]) [119, 71] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [71, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First71Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [71, 127]) [127, 71] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [71, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First71Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [71, 255]) [255, 71] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [71, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First71Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [71]) [71] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [71] = [71, 79, 87, 95, 103, 111, 119, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First71Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First71Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First71Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First71Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First71Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First71Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First71Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First71Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First71Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First71Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First75Second75 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [75, 75]) [75, 75] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [75, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First75Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [75, 79]) [79, 75] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [75, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First75Second91 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [75, 91]) [91, 75] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [75, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First75Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [75, 95]) [95, 75] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [75, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First75Second107 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [75, 107]) [107, 75] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [75, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First75Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [75, 111]) [111, 75] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [75, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First75Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [75, 123]) [123, 75] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [75, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First75Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [75, 127]) [127, 75] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [75, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First75Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [75, 255]) [255, 75] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [75, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First75Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [75]) [75] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [75] = [75, 79, 91, 95, 107, 111, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First75Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First75Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First75Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First75Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First75Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First75Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First75Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First75Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First75Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First75Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First79Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [79, 79]) [79, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First79Second87 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [79, 87]) [87, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First79Second91 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [79, 91]) [91, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First79Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [79, 95]) [95, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First79Second103 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [79, 103]) [103, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First79Second107 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [79, 107]) [107, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First79Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [79, 111]) [111, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First79Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [79, 119]) [119, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First79Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [79, 123]) [123, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First79Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [79, 127]) [127, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First79Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [79, 255]) [255, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First79Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [79]) [79] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [79] = [79, 87, 91, 95, 103, 107, 111, 119, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First79Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First79Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First79Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First79Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First79Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First79Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First79Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First79Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First79Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First79Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First79Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First79Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First83Second83 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [83, 83]) [83, 83] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [83, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First83Second87 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [83, 87]) [87, 83] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [83, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First83Second91 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [83, 91]) [91, 83] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [83, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First83Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [83, 95]) [95, 83] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [83, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First83Second115 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [83, 115]) [115, 83] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [83, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First83Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [83, 119]) [119, 83] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [83, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First83Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [83, 123]) [123, 83] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [83, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First83Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [83, 127]) [127, 83] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [83, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First83Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [83, 255]) [255, 83] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [83, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First83Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [83]) [83] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [83] = [83, 87, 91, 95, 115, 119, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First83Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First83Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First83Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First83Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First83Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First83Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First83Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First83Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First83Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First83Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First87Second87 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [87, 87]) [87, 87] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [87, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First87Second91 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [87, 91]) [91, 87] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [87, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First87Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [87, 95]) [95, 87] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [87, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First87Second103 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [87, 103]) [103, 87] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [87, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First87Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [87, 111]) [111, 87] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [87, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First87Second115 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [87, 115]) [115, 87] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [87, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First87Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [87, 119]) [119, 87] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [87, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First87Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [87, 123]) [123, 87] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [87, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First87Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [87, 127]) [127, 87] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [87, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First87Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [87, 255]) [255, 87] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [87, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First87Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [87]) [87] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [87] = [87, 91, 95, 103, 111, 115, 119, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First87Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First87Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First87Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First87Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First87Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First87Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First87Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First87Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First87Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First87Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First87Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First91Second91 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [91, 91]) [91, 91] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [91, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First91Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [91, 95]) [95, 91] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [91, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First91Second107 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [91, 107]) [107, 91] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [91, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First91Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [91, 111]) [111, 91] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [91, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First91Second115 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [91, 115]) [115, 91] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [91, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First91Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [91, 119]) [119, 91] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [91, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First91Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [91, 123]) [123, 91] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [91, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First91Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [91, 127]) [127, 91] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [91, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First91Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [91, 255]) [255, 91] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [91, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First91Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [91]) [91] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [91] = [91, 95, 107, 111, 115, 119, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First91Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First91Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First91Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First91Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First91Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First91Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First91Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First91Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First91Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First91Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First95Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [95, 95]) [95, 95] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First95Second103 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [95, 103]) [103, 95] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First95Second107 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [95, 107]) [107, 95] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First95Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [95, 111]) [111, 95] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First95Second115 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [95, 115]) [115, 95] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First95Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [95, 119]) [119, 95] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First95Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [95, 123]) [123, 95] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First95Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [95, 127]) [127, 95] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First95Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [95, 255]) [255, 95] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First95Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [95]) [95] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [95] = [95, 103, 107, 111, 115, 119, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First95Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First95Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First95Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First95Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First95Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First95Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First95Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First95Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First95Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First95Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First99Second99 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [99, 99]) [99, 99] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [99, 99]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First99Second103 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [99, 103]) [103, 99] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [99, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First99Second107 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [99, 107]) [107, 99] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [99, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First99Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [99, 111]) [111, 99] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [99, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First99Second115 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [99, 115]) [115, 99] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [99, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First99Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [99, 119]) [119, 99] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [99, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First99Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [99, 123]) [123, 99] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [99, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First99Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [99, 127]) [127, 99] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [99, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First99Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [99, 255]) [255, 99] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [99, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First99Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [99]) [99] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [99] = [99, 103, 107, 111, 115, 119, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First99Second99
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First99Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First99Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First99Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First99Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First99Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First99Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First99Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First99Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First99Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First103Second103 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [103, 103]) [103, 103] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [103, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First103Second107 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [103, 107]) [107, 103] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [103, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First103Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [103, 111]) [111, 103] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [103, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First103Second115 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [103, 115]) [115, 103] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [103, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First103Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [103, 119]) [119, 103] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [103, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First103Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [103, 123]) [123, 103] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [103, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First103Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [103, 127]) [127, 103] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [103, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First103Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [103, 255]) [255, 103] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [103, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First103Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [103]) [103] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [103] = [103, 107, 111, 115, 119, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First103Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First103Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First103Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First103Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First103Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First103Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First103Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First103Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First103Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First107Second107 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [107, 107]) [107, 107] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [107, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First107Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [107, 111]) [111, 107] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [107, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First107Second115 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [107, 115]) [115, 107] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [107, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First107Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [107, 119]) [119, 107] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [107, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First107Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [107, 123]) [123, 107] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [107, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First107Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [107, 127]) [127, 107] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [107, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First107Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [107, 255]) [255, 107] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [107, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First107Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [107]) [107] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [107] = [107, 111, 115, 119, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First107Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First107Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First107Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First107Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First107Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First107Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First107Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First107Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First111Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [111, 111]) [111, 111] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [111, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First111Second115 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [111, 115]) [115, 111] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [111, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First111Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [111, 119]) [119, 111] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [111, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First111Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [111, 123]) [123, 111] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [111, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First111Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [111, 127]) [127, 111] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [111, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First111Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [111, 255]) [255, 111] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [111, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First111Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [111]) [111] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [111] = [111, 115, 119, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First111Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First111Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First111Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First111Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First111Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First111Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First111Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First115Second115 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [115, 115]) [115, 115] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [115, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First115Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [115, 119]) [119, 115] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [115, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First115Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [115, 123]) [123, 115] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [115, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First115Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [115, 127]) [127, 115] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [115, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First115Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [115, 255]) [255, 115] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [115, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First115Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [115]) [115] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [115] = [115, 119, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First115Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First115Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First115Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First115Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First115Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First115Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First119Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [119, 119]) [119, 119] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [119, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First119Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [119, 123]) [123, 119] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [119, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First119Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [119, 127]) [127, 119] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [119, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First119Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [119, 255]) [255, 119] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [119, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First119Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [119]) [119] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [119] = [119, 123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First119Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First119Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First119Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First119Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First119Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First123Second123 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [123, 123]) [123, 123] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [123, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First123Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [123, 127]) [127, 123] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [123, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First123Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [123, 255]) [255, 123] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [123, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First123Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [123]) [123] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [123] = [123, 127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First123Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First123Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First123Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First123Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First127Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [127, 127]) [127, 127] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [127, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First127Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [127, 255]) [255, 127] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [127, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First127Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [127]) [127] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [127] = [127, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First127Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First127Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First127Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First255Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [255, 255]) [255, 255] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [255, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First255Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [255]) [255] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111After [255] = [255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First255Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First255Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache 4 FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Options [] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro first present
  change first ∈ [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 71, 75, 79, 83, 87, 91, 95, 99, 103, 107, 111, 115, 119, 123, 127, 255] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First3Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First5Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First6Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First7Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First9Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First10Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First11Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First12Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First13Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First14Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First15Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First17Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First18Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First19Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First20Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First21Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First22Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First23Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First24Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First25Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First26Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First27Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First28Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First29Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First30Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First31Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First39Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First43Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First47Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First51Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First55Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First59Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First63Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First71Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First75Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First79Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First83Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First87Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First91Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First95Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First99Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First103Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First107Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First111Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First115Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First119Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First123Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First127Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111First255Scanned

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Verified
    (bank : RelabelBank) (prepare : Rows → RelabelLower) (witnesses : List RankPrefixWitness) :
    scanFilteredLast (commonCache FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Lower) 4 (upperChoices FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Lower) []
      (fun upper => rankPrefixRejects witnesses upper ||
        prunedMixedLeaf 8 12 (lowDimensionalPairPartitionCheck 2 12)
          bank (prepare upper) FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Lower upper) = true := by
  rw [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Cache_eq, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Options_eq]
  refine scanFilteredLast_mono (fun upper accepted => ?_) FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Scanned
  unfold FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Check at accepted
  unfold prunedMixedLeaf
  simp only [noPrincipalUpper_eq_list]
  simp only [Bool.or_eq_true_iff] at accepted ⊢
  grind

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_111Verified

end FiniteTopology.HighTarget
