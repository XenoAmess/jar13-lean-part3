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

def FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Lower : Rows := [0, 0, 0, 0, 0, 3, 39, 43]

def FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Options : List Nat := [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 111, 119, 127, 175, 187, 191, 239, 255]

def FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache : Array Bool := #[false, true, true, false, true, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Options_eq : upperChoices FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Lower = FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Options := by
  decide +kernel

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache_eq : commonCache FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Lower = FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache := by
  decide +kernel

def FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Following (options : List Nat) (chosen : Nat) : List Nat :=
  options.filter fun later => decide (chosen ≤ later) && compatible FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache chosen later

def FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After (prior : Rows) : List Nat :=
  prior.foldl FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Following FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Options

def FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check (upper : Rows) : Bool :=
  !(twiceCovered 8 (upper.foldl addCoverage (0,0))) ||
    let above := transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Lower ++ upper)
    !(noPrincipalUpperList 12 above) || lowDimensionalPairPartitionCheck 2 12 above

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache_eq
#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Options_eq

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second3 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [3, 3]) [3, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 3]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second7 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [3, 7]) [7, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 7]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second11 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [3, 11]) [11, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 11]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second12 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [3, 12]) [12, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 12]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [3, 15]) [15, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second19 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [3, 19]) [19, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second20 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [3, 20]) [20, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 20]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [3, 23]) [23, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second24 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [3, 24]) [24, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 24]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [3, 27]) [27, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [3, 28]) [28, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [3, 31]) [31, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [3, 39]) [39, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [3, 43]) [43, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [3, 47]) [47, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [3, 51]) [51, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [3, 55]) [55, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [3, 59]) [59, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [3, 63]) [63, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [3, 111]) [111, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [3, 119]) [119, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [3, 127]) [127, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [3, 175]) [175, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second187 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [3, 187]) [187, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 187]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [3, 191]) [191, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [3, 239]) [239, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [3, 255]) [255, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [3]) [3] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [3] = [3, 7, 11, 12, 15, 19, 20, 23, 24, 27, 28, 31, 39, 43, 47, 51, 55, 59, 63, 111, 119, 127, 175, 187, 191, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second3
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second7
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second11
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second12
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second20
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second24
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second187
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second5 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [5, 5]) [5, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 5]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second7 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [5, 7]) [7, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 7]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second10 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [5, 10]) [10, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 10]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second13 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [5, 13]) [13, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 13]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [5, 15]) [15, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second18 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [5, 18]) [18, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 18]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second21 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [5, 21]) [21, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [5, 23]) [23, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second24 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [5, 24]) [24, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 24]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [5, 26]) [26, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [5, 29]) [29, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [5, 31]) [31, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [5, 39]) [39, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [5, 47]) [47, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [5, 55]) [55, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [5, 63]) [63, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [5, 111]) [111, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [5, 119]) [119, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [5, 127]) [127, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [5, 175]) [175, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [5, 191]) [191, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [5, 239]) [239, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [5, 255]) [255, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [5]) [5] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [5] = [5, 7, 10, 13, 15, 18, 21, 23, 24, 26, 29, 31, 39, 47, 55, 63, 111, 119, 127, 175, 191, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second5
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second7
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second10
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second13
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second18
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second24
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second6 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [6, 6]) [6, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 6]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second7 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [6, 7]) [7, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 7]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second9 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [6, 9]) [9, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 9]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second14 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [6, 14]) [14, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 14]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [6, 15]) [15, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second17 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [6, 17]) [17, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 17]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [6, 22]) [22, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [6, 23]) [23, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second24 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [6, 24]) [24, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 24]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [6, 25]) [25, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [6, 30]) [30, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [6, 31]) [31, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [6, 39]) [39, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [6, 47]) [47, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [6, 55]) [55, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [6, 63]) [63, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [6, 111]) [111, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [6, 119]) [119, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [6, 127]) [127, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [6, 175]) [175, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [6, 191]) [191, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [6, 239]) [239, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [6, 255]) [255, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [6]) [6] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [6] = [6, 7, 9, 14, 15, 17, 22, 23, 24, 25, 30, 31, 39, 47, 55, 63, 111, 119, 127, 175, 191, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second6
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second7
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second9
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second14
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second17
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second24
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second7 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [7, 7]) [7, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 7]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second11 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [7, 11]) [11, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 11]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second13 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [7, 13]) [13, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 13]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second14 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [7, 14]) [14, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 14]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [7, 15]) [15, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second19 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [7, 19]) [19, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second21 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [7, 21]) [21, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [7, 22]) [22, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [7, 23]) [23, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second24 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [7, 24]) [24, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 24]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [7, 27]) [27, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [7, 29]) [29, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [7, 30]) [30, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [7, 31]) [31, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [7, 39]) [39, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [7, 43]) [43, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [7, 47]) [47, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [7, 51]) [51, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [7, 55]) [55, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [7, 59]) [59, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [7, 63]) [63, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [7, 111]) [111, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [7, 119]) [119, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [7, 127]) [127, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [7, 175]) [175, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second187 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [7, 187]) [187, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 187]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [7, 191]) [191, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [7, 239]) [239, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [7, 255]) [255, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [7]) [7] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [7] = [7, 11, 13, 14, 15, 19, 21, 22, 23, 24, 27, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 111, 119, 127, 175, 187, 191, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second7
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second11
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second13
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second14
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second24
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second187
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second9 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [9, 9]) [9, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 9]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second11 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [9, 11]) [11, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 11]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second13 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [9, 13]) [13, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 13]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [9, 15]) [15, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second18 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [9, 18]) [18, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 18]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second20 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [9, 20]) [20, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 20]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [9, 22]) [22, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [9, 25]) [25, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [9, 27]) [27, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [9, 29]) [29, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [9, 31]) [31, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [9, 43]) [43, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [9, 47]) [47, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [9, 59]) [59, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [9, 63]) [63, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [9, 111]) [111, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [9, 127]) [127, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [9, 175]) [175, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second187 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [9, 187]) [187, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 187]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [9, 191]) [191, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [9, 239]) [239, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [9, 255]) [255, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [9]) [9] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [9] = [9, 11, 13, 15, 18, 20, 22, 25, 27, 29, 31, 43, 47, 59, 63, 111, 127, 175, 187, 191, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second9
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second11
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second13
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second18
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second20
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second187
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second10 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [10, 10]) [10, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 10]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second11 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [10, 11]) [11, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 11]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second14 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [10, 14]) [14, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 14]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [10, 15]) [15, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second17 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [10, 17]) [17, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 17]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second20 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [10, 20]) [20, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 20]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second21 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [10, 21]) [21, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [10, 26]) [26, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [10, 27]) [27, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [10, 30]) [30, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [10, 31]) [31, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [10, 43]) [43, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [10, 47]) [47, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [10, 59]) [59, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [10, 63]) [63, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [10, 111]) [111, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [10, 127]) [127, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [10, 175]) [175, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second187 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [10, 187]) [187, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 187]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [10, 191]) [191, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [10, 239]) [239, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [10, 255]) [255, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [10]) [10] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [10] = [10, 11, 14, 15, 17, 20, 21, 26, 27, 30, 31, 43, 47, 59, 63, 111, 127, 175, 187, 191, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second10
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second11
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second14
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second17
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second20
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second187
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second11 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [11, 11]) [11, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 11]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second13 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [11, 13]) [13, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 13]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second14 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [11, 14]) [14, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 14]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [11, 15]) [15, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second19 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [11, 19]) [19, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second20 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [11, 20]) [20, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 20]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [11, 23]) [23, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [11, 25]) [25, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [11, 26]) [26, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [11, 27]) [27, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [11, 29]) [29, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [11, 30]) [30, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [11, 31]) [31, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [11, 39]) [39, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [11, 43]) [43, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [11, 47]) [47, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [11, 51]) [51, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [11, 55]) [55, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [11, 59]) [59, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [11, 63]) [63, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [11, 111]) [111, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [11, 119]) [119, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [11, 127]) [127, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [11, 175]) [175, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second187 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [11, 187]) [187, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 187]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [11, 191]) [191, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [11, 239]) [239, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [11, 255]) [255, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [11]) [11] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [11] = [11, 13, 14, 15, 19, 20, 23, 25, 26, 27, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 111, 119, 127, 175, 187, 191, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second11
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second13
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second14
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second20
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second187
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second12 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [12, 12]) [12, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 12]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second13 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [12, 13]) [13, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 13]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second14 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [12, 14]) [14, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 14]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [12, 15]) [15, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second17 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [12, 17]) [17, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 17]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second18 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [12, 18]) [18, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 18]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second19 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [12, 19]) [19, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [12, 28]) [28, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [12, 29]) [29, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [12, 30]) [30, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [12, 31]) [31, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [12, 47]) [47, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [12, 51]) [51, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [12, 63]) [63, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [12, 111]) [111, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [12, 127]) [127, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [12, 175]) [175, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [12, 191]) [191, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [12, 239]) [239, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [12, 255]) [255, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [12]) [12] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [12] = [12, 13, 14, 15, 17, 18, 19, 28, 29, 30, 31, 47, 51, 63, 111, 127, 175, 191, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second12
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second13
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second14
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second17
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second18
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second13 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [13, 13]) [13, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 13]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second14 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [13, 14]) [14, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 14]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [13, 15]) [15, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second18 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [13, 18]) [18, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 18]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second21 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [13, 21]) [21, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [13, 23]) [23, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [13, 25]) [25, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [13, 27]) [27, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [13, 28]) [28, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [13, 29]) [29, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [13, 30]) [30, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [13, 31]) [31, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [13, 39]) [39, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [13, 43]) [43, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [13, 47]) [47, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [13, 55]) [55, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [13, 59]) [59, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [13, 63]) [63, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [13, 111]) [111, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [13, 119]) [119, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [13, 127]) [127, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [13, 175]) [175, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second187 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [13, 187]) [187, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 187]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [13, 191]) [191, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [13, 239]) [239, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [13, 255]) [255, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [13]) [13] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [13] = [13, 14, 15, 18, 21, 23, 25, 27, 28, 29, 30, 31, 39, 43, 47, 55, 59, 63, 111, 119, 127, 175, 187, 191, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second13
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second14
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second18
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second187
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second14 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [14, 14]) [14, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 14]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [14, 15]) [15, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second17 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [14, 17]) [17, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 17]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [14, 22]) [22, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [14, 23]) [23, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [14, 26]) [26, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [14, 27]) [27, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [14, 28]) [28, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [14, 29]) [29, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [14, 30]) [30, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [14, 31]) [31, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [14, 39]) [39, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [14, 43]) [43, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [14, 47]) [47, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [14, 55]) [55, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [14, 59]) [59, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [14, 63]) [63, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [14, 111]) [111, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [14, 119]) [119, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [14, 127]) [127, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [14, 175]) [175, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second187 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [14, 187]) [187, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 187]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [14, 191]) [191, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [14, 239]) [239, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [14, 255]) [255, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [14]) [14] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [14] = [14, 15, 17, 22, 23, 26, 27, 28, 29, 30, 31, 39, 43, 47, 55, 59, 63, 111, 119, 127, 175, 187, 191, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second14
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second17
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second187
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [15, 15]) [15, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second19 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [15, 19]) [19, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second21 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [15, 21]) [21, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [15, 22]) [22, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [15, 23]) [23, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [15, 25]) [25, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [15, 26]) [26, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [15, 27]) [27, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [15, 28]) [28, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [15, 29]) [29, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [15, 30]) [30, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [15, 31]) [31, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [15, 39]) [39, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [15, 43]) [43, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [15, 47]) [47, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [15, 51]) [51, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [15, 55]) [55, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [15, 59]) [59, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [15, 63]) [63, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [15, 111]) [111, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [15, 119]) [119, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [15, 127]) [127, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [15, 175]) [175, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second187 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [15, 187]) [187, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 187]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [15, 191]) [191, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [15, 239]) [239, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [15, 255]) [255, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [15]) [15] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [15] = [15, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 111, 119, 127, 175, 187, 191, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second187
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First17Second17 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [17, 17]) [17, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 17]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First17Second19 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [17, 19]) [19, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First17Second21 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [17, 21]) [21, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First17Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [17, 23]) [23, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First17Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [17, 25]) [25, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First17Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [17, 27]) [27, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First17Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [17, 29]) [29, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First17Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [17, 31]) [31, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First17Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [17, 51]) [51, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First17Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [17, 55]) [55, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First17Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [17, 59]) [59, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First17Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [17, 63]) [63, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First17Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [17, 119]) [119, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First17Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [17, 127]) [127, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First17Second187 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [17, 187]) [187, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 187]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First17Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [17, 191]) [191, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First17Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [17, 255]) [255, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First17Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [17]) [17] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [17] = [17, 19, 21, 23, 25, 27, 29, 31, 51, 55, 59, 63, 119, 127, 187, 191, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First17Second17
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First17Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First17Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First17Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First17Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First17Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First17Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First17Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First17Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First17Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First17Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First17Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First17Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First17Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First17Second187
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First17Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First17Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First17Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First18Second18 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [18, 18]) [18, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 18]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First18Second19 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [18, 19]) [19, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First18Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [18, 22]) [22, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First18Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [18, 23]) [23, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First18Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [18, 26]) [26, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First18Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [18, 27]) [27, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First18Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [18, 30]) [30, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First18Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [18, 31]) [31, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First18Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [18, 51]) [51, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First18Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [18, 55]) [55, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First18Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [18, 59]) [59, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First18Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [18, 63]) [63, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First18Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [18, 119]) [119, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First18Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [18, 127]) [127, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First18Second187 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [18, 187]) [187, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 187]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First18Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [18, 191]) [191, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First18Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [18, 255]) [255, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First18Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [18]) [18] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [18] = [18, 19, 22, 23, 26, 27, 30, 31, 51, 55, 59, 63, 119, 127, 187, 191, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First18Second18
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First18Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First18Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First18Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First18Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First18Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First18Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First18Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First18Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First18Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First18Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First18Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First18Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First18Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First18Second187
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First18Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First18Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First18Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second19 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [19, 19]) [19, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second21 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [19, 21]) [21, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [19, 22]) [22, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [19, 23]) [23, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [19, 25]) [25, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [19, 26]) [26, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [19, 27]) [27, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [19, 29]) [29, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [19, 30]) [30, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [19, 31]) [31, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [19, 39]) [39, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [19, 43]) [43, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [19, 47]) [47, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [19, 51]) [51, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [19, 55]) [55, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [19, 59]) [59, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [19, 63]) [63, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [19, 111]) [111, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [19, 119]) [119, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [19, 127]) [127, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [19, 175]) [175, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second187 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [19, 187]) [187, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 187]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [19, 191]) [191, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [19, 239]) [239, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [19, 255]) [255, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [19]) [19] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [19] = [19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 111, 119, 127, 175, 187, 191, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second187
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First20Second20 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [20, 20]) [20, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 20]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First20Second21 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [20, 21]) [21, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First20Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [20, 22]) [22, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First20Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [20, 23]) [23, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First20Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [20, 28]) [28, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First20Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [20, 29]) [29, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First20Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [20, 30]) [30, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First20Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [20, 31]) [31, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First20Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [20, 43]) [43, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First20Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [20, 55]) [55, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First20Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [20, 63]) [63, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First20Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [20, 119]) [119, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First20Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [20, 127]) [127, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First20Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [20, 191]) [191, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First20Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [20, 255]) [255, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First20Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [20]) [20] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [20] = [20, 21, 22, 23, 28, 29, 30, 31, 43, 55, 63, 119, 127, 191, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First20Second20
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First20Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First20Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First20Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First20Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First20Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First20Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First20Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First20Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First20Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First20Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First20Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First20Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First20Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First20Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First20Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second21 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [21, 21]) [21, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [21, 22]) [22, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [21, 23]) [23, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [21, 25]) [25, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [21, 27]) [27, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [21, 28]) [28, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [21, 29]) [29, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [21, 30]) [30, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [21, 31]) [31, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [21, 39]) [39, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [21, 47]) [47, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [21, 51]) [51, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [21, 55]) [55, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [21, 59]) [59, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [21, 63]) [63, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [21, 111]) [111, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [21, 119]) [119, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [21, 127]) [127, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [21, 175]) [175, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second187 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [21, 187]) [187, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 187]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [21, 191]) [191, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [21, 239]) [239, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [21, 255]) [255, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [21]) [21] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [21] = [21, 22, 23, 25, 27, 28, 29, 30, 31, 39, 47, 51, 55, 59, 63, 111, 119, 127, 175, 187, 191, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second187
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [22, 22]) [22, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [22, 23]) [23, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [22, 26]) [26, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [22, 27]) [27, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [22, 28]) [28, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [22, 29]) [29, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [22, 30]) [30, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [22, 31]) [31, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [22, 39]) [39, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [22, 47]) [47, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [22, 51]) [51, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [22, 55]) [55, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [22, 59]) [59, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [22, 63]) [63, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [22, 111]) [111, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [22, 119]) [119, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [22, 127]) [127, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [22, 175]) [175, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second187 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [22, 187]) [187, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 187]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [22, 191]) [191, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [22, 239]) [239, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [22, 255]) [255, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [22]) [22] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [22] = [22, 23, 26, 27, 28, 29, 30, 31, 39, 47, 51, 55, 59, 63, 111, 119, 127, 175, 187, 191, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second187
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [23, 23]) [23, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [23, 25]) [25, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [23, 26]) [26, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [23, 27]) [27, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [23, 28]) [28, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [23, 29]) [29, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [23, 30]) [30, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [23, 31]) [31, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [23, 39]) [39, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [23, 43]) [43, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [23, 47]) [47, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [23, 51]) [51, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [23, 55]) [55, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [23, 59]) [59, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [23, 63]) [63, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [23, 111]) [111, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [23, 119]) [119, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [23, 127]) [127, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [23, 175]) [175, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second187 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [23, 187]) [187, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 187]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [23, 191]) [191, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [23, 239]) [239, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [23, 255]) [255, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [23]) [23] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [23] = [23, 25, 26, 27, 28, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 111, 119, 127, 175, 187, 191, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second187
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First24Second24 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [24, 24]) [24, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 24]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First24Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [24, 25]) [25, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First24Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [24, 26]) [26, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First24Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [24, 27]) [27, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First24Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [24, 28]) [28, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First24Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [24, 29]) [29, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First24Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [24, 30]) [30, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First24Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [24, 31]) [31, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First24Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [24, 39]) [39, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First24Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [24, 59]) [59, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First24Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [24, 63]) [63, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First24Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [24, 127]) [127, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First24Second187 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [24, 187]) [187, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 187]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First24Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [24, 191]) [191, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First24Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [24, 255]) [255, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First24Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [24]) [24] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [24] = [24, 25, 26, 27, 28, 29, 30, 31, 39, 59, 63, 127, 187, 191, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First24Second24
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First24Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First24Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First24Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First24Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First24Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First24Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First24Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First24Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First24Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First24Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First24Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First24Second187
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First24Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First24Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First24Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [25, 25]) [25, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [25, 26]) [26, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [25, 27]) [27, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [25, 28]) [28, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [25, 29]) [29, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [25, 30]) [30, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [25, 31]) [31, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [25, 43]) [43, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [25, 47]) [47, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [25, 51]) [51, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [25, 55]) [55, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [25, 59]) [59, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [25, 63]) [63, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [25, 111]) [111, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [25, 119]) [119, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [25, 127]) [127, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [25, 175]) [175, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second187 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [25, 187]) [187, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 187]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [25, 191]) [191, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [25, 239]) [239, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [25, 255]) [255, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [25]) [25] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [25] = [25, 26, 27, 28, 29, 30, 31, 43, 47, 51, 55, 59, 63, 111, 119, 127, 175, 187, 191, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second187
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [26, 26]) [26, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [26, 27]) [27, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [26, 28]) [28, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [26, 29]) [29, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [26, 30]) [30, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [26, 31]) [31, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [26, 43]) [43, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [26, 47]) [47, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [26, 51]) [51, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [26, 55]) [55, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [26, 59]) [59, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [26, 63]) [63, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [26, 111]) [111, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [26, 119]) [119, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [26, 127]) [127, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [26, 175]) [175, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second187 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [26, 187]) [187, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 187]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [26, 191]) [191, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [26, 239]) [239, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [26, 255]) [255, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [26]) [26] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [26] = [26, 27, 28, 29, 30, 31, 43, 47, 51, 55, 59, 63, 111, 119, 127, 175, 187, 191, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second187
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [27, 27]) [27, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [27, 28]) [28, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [27, 29]) [29, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [27, 30]) [30, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [27, 31]) [31, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [27, 39]) [39, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [27, 43]) [43, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [27, 47]) [47, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [27, 51]) [51, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [27, 55]) [55, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [27, 59]) [59, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [27, 63]) [63, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [27, 111]) [111, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [27, 119]) [119, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [27, 127]) [127, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [27, 175]) [175, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second187 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [27, 187]) [187, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 187]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [27, 191]) [191, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [27, 239]) [239, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [27, 255]) [255, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [27]) [27] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [27] = [27, 28, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 111, 119, 127, 175, 187, 191, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second187
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First28Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [28, 28]) [28, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First28Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [28, 29]) [29, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First28Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [28, 30]) [30, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First28Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [28, 31]) [31, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First28Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [28, 47]) [47, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First28Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [28, 55]) [55, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First28Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [28, 59]) [59, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First28Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [28, 63]) [63, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First28Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [28, 111]) [111, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First28Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [28, 119]) [119, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First28Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [28, 127]) [127, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First28Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [28, 175]) [175, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First28Second187 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [28, 187]) [187, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 187]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First28Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [28, 191]) [191, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First28Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [28, 239]) [239, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First28Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [28, 255]) [255, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First28Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [28]) [28] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [28] = [28, 29, 30, 31, 47, 55, 59, 63, 111, 119, 127, 175, 187, 191, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First28Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First28Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First28Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First28Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First28Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First28Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First28Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First28Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First28Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First28Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First28Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First28Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First28Second187
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First28Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First28Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First28Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First28Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First29Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [29, 29]) [29, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First29Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [29, 30]) [30, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First29Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [29, 31]) [31, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First29Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [29, 39]) [39, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First29Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [29, 43]) [43, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First29Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [29, 47]) [47, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First29Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [29, 51]) [51, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First29Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [29, 55]) [55, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First29Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [29, 59]) [59, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First29Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [29, 63]) [63, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First29Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [29, 111]) [111, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First29Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [29, 119]) [119, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First29Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [29, 127]) [127, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First29Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [29, 175]) [175, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First29Second187 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [29, 187]) [187, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 187]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First29Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [29, 191]) [191, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First29Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [29, 239]) [239, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First29Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [29, 255]) [255, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First29Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [29]) [29] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [29] = [29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 111, 119, 127, 175, 187, 191, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First29Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First29Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First29Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First29Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First29Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First29Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First29Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First29Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First29Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First29Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First29Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First29Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First29Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First29Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First29Second187
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First29Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First29Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First29Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First29Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First30Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [30, 30]) [30, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First30Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [30, 31]) [31, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First30Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [30, 39]) [39, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First30Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [30, 43]) [43, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First30Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [30, 47]) [47, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First30Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [30, 51]) [51, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First30Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [30, 55]) [55, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First30Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [30, 59]) [59, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First30Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [30, 63]) [63, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First30Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [30, 111]) [111, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First30Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [30, 119]) [119, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First30Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [30, 127]) [127, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First30Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [30, 175]) [175, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First30Second187 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [30, 187]) [187, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 187]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First30Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [30, 191]) [191, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First30Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [30, 239]) [239, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First30Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [30, 255]) [255, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First30Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [30]) [30] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [30] = [30, 31, 39, 43, 47, 51, 55, 59, 63, 111, 119, 127, 175, 187, 191, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First30Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First30Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First30Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First30Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First30Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First30Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First30Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First30Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First30Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First30Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First30Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First30Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First30Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First30Second187
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First30Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First30Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First30Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First30Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First31Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [31, 31]) [31, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First31Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [31, 39]) [39, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First31Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [31, 43]) [43, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First31Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [31, 47]) [47, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First31Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [31, 51]) [51, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First31Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [31, 55]) [55, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First31Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [31, 59]) [59, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First31Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [31, 63]) [63, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First31Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [31, 111]) [111, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First31Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [31, 119]) [119, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First31Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [31, 127]) [127, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First31Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [31, 175]) [175, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First31Second187 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [31, 187]) [187, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 187]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First31Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [31, 191]) [191, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First31Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [31, 239]) [239, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First31Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [31, 255]) [255, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First31Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [31]) [31] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [31] = [31, 39, 43, 47, 51, 55, 59, 63, 111, 119, 127, 175, 187, 191, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First31Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First31Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First31Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First31Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First31Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First31Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First31Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First31Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First31Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First31Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First31Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First31Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First31Second187
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First31Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First31Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First31Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First31Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First39Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [39, 39]) [39, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First39Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [39, 47]) [47, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First39Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [39, 55]) [55, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First39Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [39, 63]) [63, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First39Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [39, 111]) [111, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First39Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [39, 119]) [119, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First39Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [39, 127]) [127, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First39Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [39, 175]) [175, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First39Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [39, 191]) [191, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First39Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [39, 239]) [239, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First39Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [39, 255]) [255, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First39Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [39]) [39] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [39] = [39, 47, 55, 63, 111, 119, 127, 175, 191, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First39Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First39Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First39Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First39Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First39Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First39Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First39Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First39Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First39Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First39Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First39Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First39Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First43Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [43, 43]) [43, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First43Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [43, 47]) [47, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First43Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [43, 59]) [59, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First43Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [43, 63]) [63, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First43Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [43, 111]) [111, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First43Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [43, 127]) [127, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First43Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [43, 175]) [175, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First43Second187 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [43, 187]) [187, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 187]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First43Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [43, 191]) [191, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First43Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [43, 239]) [239, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First43Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [43, 255]) [255, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First43Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [43]) [43] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [43] = [43, 47, 59, 63, 111, 127, 175, 187, 191, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First43Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First43Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First43Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First43Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First43Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First43Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First43Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First43Second187
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First43Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First43Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First43Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First43Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First47Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [47, 47]) [47, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First47Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [47, 55]) [55, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First47Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [47, 59]) [59, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First47Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [47, 63]) [63, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First47Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [47, 111]) [111, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First47Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [47, 119]) [119, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First47Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [47, 127]) [127, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First47Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [47, 175]) [175, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First47Second187 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [47, 187]) [187, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 187]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First47Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [47, 191]) [191, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First47Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [47, 239]) [239, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First47Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [47, 255]) [255, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First47Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [47]) [47] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [47] = [47, 55, 59, 63, 111, 119, 127, 175, 187, 191, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First47Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First47Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First47Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First47Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First47Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First47Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First47Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First47Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First47Second187
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First47Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First47Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First47Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First47Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First51Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [51, 51]) [51, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First51Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [51, 55]) [55, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First51Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [51, 59]) [59, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First51Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [51, 63]) [63, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First51Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [51, 119]) [119, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First51Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [51, 127]) [127, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First51Second187 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [51, 187]) [187, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 187]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First51Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [51, 191]) [191, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First51Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [51, 255]) [255, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First51Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [51]) [51] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [51] = [51, 55, 59, 63, 119, 127, 187, 191, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First51Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First51Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First51Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First51Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First51Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First51Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First51Second187
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First51Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First51Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First51Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First55Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [55, 55]) [55, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First55Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [55, 59]) [59, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First55Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [55, 63]) [63, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First55Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [55, 111]) [111, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First55Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [55, 119]) [119, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First55Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [55, 127]) [127, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First55Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [55, 175]) [175, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First55Second187 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [55, 187]) [187, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 187]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First55Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [55, 191]) [191, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First55Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [55, 239]) [239, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First55Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [55, 255]) [255, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First55Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [55]) [55] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [55] = [55, 59, 63, 111, 119, 127, 175, 187, 191, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First55Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First55Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First55Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First55Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First55Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First55Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First55Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First55Second187
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First55Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First55Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First55Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First55Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First59Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [59, 59]) [59, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First59Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [59, 63]) [63, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First59Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [59, 111]) [111, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First59Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [59, 119]) [119, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First59Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [59, 127]) [127, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First59Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [59, 175]) [175, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First59Second187 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [59, 187]) [187, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 187]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First59Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [59, 191]) [191, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First59Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [59, 239]) [239, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First59Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [59, 255]) [255, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First59Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [59]) [59] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [59] = [59, 63, 111, 119, 127, 175, 187, 191, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First59Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First59Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First59Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First59Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First59Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First59Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First59Second187
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First59Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First59Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First59Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First59Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First63Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [63, 63]) [63, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First63Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [63, 111]) [111, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First63Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [63, 119]) [119, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First63Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [63, 127]) [127, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First63Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [63, 175]) [175, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First63Second187 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [63, 187]) [187, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 187]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First63Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [63, 191]) [191, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First63Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [63, 239]) [239, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First63Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [63, 255]) [255, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First63Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [63]) [63] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [63] = [63, 111, 119, 127, 175, 187, 191, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First63Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First63Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First63Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First63Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First63Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First63Second187
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First63Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First63Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First63Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First63Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First111Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [111, 111]) [111, 111] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [111, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First111Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [111, 127]) [127, 111] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [111, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First111Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [111, 175]) [175, 111] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [111, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First111Second187 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [111, 187]) [187, 111] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [111, 187]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First111Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [111, 191]) [191, 111] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [111, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First111Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [111, 239]) [239, 111] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [111, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First111Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [111, 255]) [255, 111] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [111, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First111Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [111]) [111] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [111] = [111, 127, 175, 187, 191, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First111Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First111Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First111Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First111Second187
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First111Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First111Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First111Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First111Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First119Second119 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [119, 119]) [119, 119] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [119, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First119Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [119, 127]) [127, 119] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [119, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First119Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [119, 175]) [175, 119] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [119, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First119Second187 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [119, 187]) [187, 119] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [119, 187]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First119Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [119, 191]) [191, 119] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [119, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First119Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [119, 255]) [255, 119] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [119, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First119Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [119]) [119] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [119] = [119, 127, 175, 187, 191, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First119Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First119Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First119Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First119Second187
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First119Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First119Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First119Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First127Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [127, 127]) [127, 127] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [127, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First127Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [127, 175]) [175, 127] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [127, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First127Second187 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [127, 187]) [187, 127] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [127, 187]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First127Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [127, 191]) [191, 127] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [127, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First127Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [127, 239]) [239, 127] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [127, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First127Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [127, 255]) [255, 127] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [127, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First127Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [127]) [127] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [127] = [127, 175, 187, 191, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First127Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First127Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First127Second187
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First127Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First127Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First127Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First127Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First175Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [175, 175]) [175, 175] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [175, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First175Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [175, 191]) [191, 175] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [175, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First175Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [175, 239]) [239, 175] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [175, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First175Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [175, 255]) [255, 175] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [175, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First175Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [175]) [175] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [175] = [175, 191, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First175Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First175Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First175Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First175Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First175Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First187Second187 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [187, 187]) [187, 187] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [187, 187]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First187Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [187, 191]) [191, 187] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [187, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First187Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [187, 255]) [255, 187] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [187, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First187Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [187]) [187] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [187] = [187, 191, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First187Second187
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First187Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First187Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First187Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First191Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [191, 191]) [191, 191] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [191, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First191Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [191, 239]) [239, 191] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [191, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First191Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [191, 255]) [255, 191] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [191, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First191Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [191]) [191] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [191] = [191, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First191Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First191Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First191Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First191Scanned

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First239Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [239]) [239] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [239] = [] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First239Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First255Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [255, 255]) [255, 255] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [255, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First255Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [255]) [255] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43After [255] = [255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First255Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First255Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache 4 FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Options [] FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro first present
  change first ∈ [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 111, 119, 127, 175, 187, 191, 239, 255] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First3Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First5Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First6Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First7Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First9Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First10Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First11Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First12Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First13Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First14Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First15Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First17Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First18Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First19Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First20Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First21Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First22Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First23Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First24Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First25Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First26Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First27Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First28Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First29Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First30Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First31Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First39Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First43Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First47Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First51Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First55Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First59Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First63Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First111Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First119Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First127Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First175Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First187Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First191Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First239Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43First255Scanned

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Verified
    (bank : RelabelBank) (prepare : Rows → RelabelLower) (witnesses : List RankPrefixWitness) :
    scanFilteredLast (commonCache FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Lower) 4 (upperChoices FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Lower) []
      (fun upper => rankPrefixRejects witnesses upper ||
        prunedMixedLeaf 8 12 (lowDimensionalPairPartitionCheck 2 12)
          bank (prepare upper) FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Lower upper) = true := by
  rw [FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Cache_eq, FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Options_eq]
  refine scanFilteredLast_mono (fun upper accepted => ?_) FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Scanned
  unfold FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Check at accepted
  unfold prunedMixedLeaf
  simp only [noPrincipalUpper_eq_list]
  simp only [Bool.or_eq_true_iff] at accepted ⊢
  grind

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_39_43Verified

end FiniteTopology.HighTarget
