module

public import FiniteTopologyLSWeakDeletionSortedLayerSupportedUpperFibre
public import FiniteTopologyLSWeakDeletionHighTargetLowDimensionalPairGraph
public import FiniteTopologyLSWeakDeletionSortedLayerUpperMaskList
public import FiniteTopologyLSWeakDeletionSortedLayerPrunedMixedSupport
public import FiniteTopologyLSWeakDeletionHighTargetLowDim534IndexedBank
public import FiniteTopologyLSWeakDeletionCheckedRankPrefixGate
public import Batteries.Tactic.OpenPrivate
import all FiniteTopologyLSWeakDeletionHighTargetLowDim534PilotScreenedFirstPair

@[expose] public section
namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 32768

open private scanFilteredLast_mono from FiniteTopologyLSWeakDeletionHighTargetLowDim534PilotScreenedFirstPair

def FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Lower : Rows := [0, 0, 0, 0, 0, 15, 15, 15]

def FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Options : List Nat := [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 63, 95, 111, 127, 159, 175, 191, 207, 223, 239, 255]

def FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache : Array Bool := #[false, true, true, false, true, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Options_eq : upperChoices FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Lower = FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Options := by
  decide +kernel

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache_eq : commonCache FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Lower = FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache := by
  decide +kernel

def FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Following (options : List Nat) (chosen : Nat) : List Nat :=
  options.filter fun later => decide (chosen ≤ later) && compatible FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache chosen later

def FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After (prior : Rows) : List Nat :=
  prior.foldl FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Following FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Options

def FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check (upper : Rows) : Bool :=
  !(twiceCovered 8 (upper.foldl addCoverage (0,0))) ||
    let above := transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Lower ++ upper)
    !(noPrincipalUpperList 12 above) || lowDimensionalPairPartitionCheck 2 12 above

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache_eq
#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Options_eq

def FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Prepare : Rows → RelabelLower
  | [63, 63, 207, 207] => ⟨8, [0, 0, 0, 0, 0, 15, 15, 15], [[0, 1, 2, 3, 4, 5, 6, 7]]⟩
  | [95, 95, 175, 175] => ⟨8, [0, 0, 0, 0, 0, 15, 15, 15], [[0, 1, 2, 3, 4, 6, 5, 7]]⟩
  | [111, 111, 159, 159] => ⟨8, [0, 0, 0, 0, 0, 15, 15, 15], [[0, 1, 2, 3, 4, 6, 7, 5]]⟩
  | _ => ⟨8, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Lower, [List.range 8]⟩

def FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15ArchiveKeys : List Rows := [[63, 63, 207, 207], [95, 95, 175, 175], [111, 111, 159, 159]]

def FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Archived (upper : Rows) : Bool :=
  FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15ArchiveKeys.any (fun row => upper == row)

def FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck (upper : Rows) : Bool :=
  FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Archived upper || FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check upper

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Route0 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Prepare [63, 63, 207, 207])
      [63, 63, 207, 207] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Lower ++ [63, 63, 207, 207])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Prepare [63, 63, 207, 207]) [63, 63, 207, 207] =
      some ⟨481, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 481 = some [4064, 4064, 4064, 4064, 768, 768, 3072, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Route1 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Prepare [95, 95, 175, 175])
      [95, 95, 175, 175] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Lower ++ [95, 95, 175, 175])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Prepare [95, 95, 175, 175]) [95, 95, 175, 175] =
      some ⟨481, #[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 481 = some [4064, 4064, 4064, 4064, 768, 768, 3072, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Route2 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Prepare [111, 111, 159, 159])
      [111, 111, 159, 159] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Lower ++ [111, 111, 159, 159])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Prepare [111, 111, 159, 159]) [111, 111, 159, 159] =
      some ⟨481, #[0, 1, 2, 3, 4, 6, 7, 5, 10, 11, 8, 9]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 481 = some [4064, 4064, 4064, 4064, 768, 768, 3072, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Archive_sound {upper : Rows} (matched : FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Archived upper = true) :
    prunedMixedLeaf 8 12 (lowDimensionalPairPartitionCheck 2 12) lowDim534IndexedBank
      (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Prepare upper) FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Lower upper = true := by
  obtain ⟨candidate, present, equal⟩ := List.any_eq_true.mp matched
  have equation : upper = candidate := beq_iff_eq.mp equal
  subst upper
  simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15ArchiveKeys, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Route0, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Route1, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Route2, Bool.true_or, Bool.or_true]

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Archive_sound

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second3 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [3, 3]) [3, 3] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 3]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second7 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [3, 7]) [7, 3] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 7]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second11 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [3, 11]) [11, 3] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 11]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second12 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [3, 12]) [12, 3] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 12]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [3, 15]) [15, 3] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second19 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [3, 19]) [19, 3] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second20 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [3, 20]) [20, 3] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 20]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [3, 23]) [23, 3] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second24 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [3, 24]) [24, 3] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 24]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [3, 27]) [27, 3] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [3, 28]) [28, 3] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [3, 31]) [31, 3] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [3, 63]) [63, 3] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [3, 95]) [95, 3] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [3, 111]) [111, 3] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [3, 127]) [127, 3] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [3, 159]) [159, 3] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [3, 175]) [175, 3] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [3, 191]) [191, 3] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second207 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [3, 207]) [207, 3] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [3, 223]) [223, 3] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [3, 239]) [239, 3] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [3, 255]) [255, 3] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [3]) [3] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [3] = [3, 7, 11, 12, 15, 19, 20, 23, 24, 27, 28, 31, 63, 95, 111, 127, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second3
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second7
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second11
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second12
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second20
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second24
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second5 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [5, 5]) [5, 5] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 5]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second7 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [5, 7]) [7, 5] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 7]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second10 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [5, 10]) [10, 5] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 10]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second13 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [5, 13]) [13, 5] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 13]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [5, 15]) [15, 5] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second18 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [5, 18]) [18, 5] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 18]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second21 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [5, 21]) [21, 5] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [5, 23]) [23, 5] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second24 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [5, 24]) [24, 5] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 24]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [5, 26]) [26, 5] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [5, 29]) [29, 5] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [5, 31]) [31, 5] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [5, 63]) [63, 5] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [5, 95]) [95, 5] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [5, 111]) [111, 5] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [5, 127]) [127, 5] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [5, 159]) [159, 5] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [5, 175]) [175, 5] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [5, 191]) [191, 5] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second207 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [5, 207]) [207, 5] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [5, 223]) [223, 5] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [5, 239]) [239, 5] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [5, 255]) [255, 5] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [5]) [5] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [5] = [5, 7, 10, 13, 15, 18, 21, 23, 24, 26, 29, 31, 63, 95, 111, 127, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second5
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second7
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second10
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second13
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second18
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second24
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second6 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [6, 6]) [6, 6] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 6]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second7 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [6, 7]) [7, 6] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 7]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second9 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [6, 9]) [9, 6] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 9]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second14 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [6, 14]) [14, 6] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 14]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [6, 15]) [15, 6] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second17 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [6, 17]) [17, 6] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 17]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [6, 22]) [22, 6] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [6, 23]) [23, 6] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second24 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [6, 24]) [24, 6] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 24]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [6, 25]) [25, 6] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [6, 30]) [30, 6] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [6, 31]) [31, 6] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [6, 63]) [63, 6] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [6, 95]) [95, 6] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [6, 111]) [111, 6] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [6, 127]) [127, 6] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [6, 159]) [159, 6] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [6, 175]) [175, 6] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [6, 191]) [191, 6] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second207 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [6, 207]) [207, 6] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [6, 223]) [223, 6] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [6, 239]) [239, 6] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [6, 255]) [255, 6] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [6]) [6] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [6] = [6, 7, 9, 14, 15, 17, 22, 23, 24, 25, 30, 31, 63, 95, 111, 127, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second6
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second7
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second9
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second14
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second17
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second24
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second7 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [7, 7]) [7, 7] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 7]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second11 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [7, 11]) [11, 7] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 11]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second13 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [7, 13]) [13, 7] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 13]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second14 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [7, 14]) [14, 7] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 14]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [7, 15]) [15, 7] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second19 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [7, 19]) [19, 7] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second21 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [7, 21]) [21, 7] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [7, 22]) [22, 7] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [7, 23]) [23, 7] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second24 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [7, 24]) [24, 7] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 24]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [7, 27]) [27, 7] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [7, 29]) [29, 7] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [7, 30]) [30, 7] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [7, 31]) [31, 7] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [7, 63]) [63, 7] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [7, 95]) [95, 7] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [7, 111]) [111, 7] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [7, 127]) [127, 7] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [7, 159]) [159, 7] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [7, 175]) [175, 7] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [7, 191]) [191, 7] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second207 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [7, 207]) [207, 7] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [7, 223]) [223, 7] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [7, 239]) [239, 7] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [7, 255]) [255, 7] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [7]) [7] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [7] = [7, 11, 13, 14, 15, 19, 21, 22, 23, 24, 27, 29, 30, 31, 63, 95, 111, 127, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second7
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second11
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second13
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second14
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second24
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second9 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [9, 9]) [9, 9] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 9]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second11 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [9, 11]) [11, 9] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 11]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second13 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [9, 13]) [13, 9] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 13]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [9, 15]) [15, 9] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second18 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [9, 18]) [18, 9] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 18]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second20 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [9, 20]) [20, 9] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 20]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [9, 22]) [22, 9] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [9, 25]) [25, 9] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [9, 27]) [27, 9] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [9, 29]) [29, 9] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [9, 31]) [31, 9] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [9, 63]) [63, 9] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [9, 95]) [95, 9] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [9, 111]) [111, 9] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [9, 127]) [127, 9] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [9, 159]) [159, 9] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [9, 175]) [175, 9] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [9, 191]) [191, 9] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second207 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [9, 207]) [207, 9] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [9, 223]) [223, 9] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [9, 239]) [239, 9] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [9, 255]) [255, 9] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [9]) [9] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [9] = [9, 11, 13, 15, 18, 20, 22, 25, 27, 29, 31, 63, 95, 111, 127, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second9
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second11
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second13
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second18
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second20
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second10 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [10, 10]) [10, 10] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 10]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second11 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [10, 11]) [11, 10] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 11]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second14 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [10, 14]) [14, 10] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 14]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [10, 15]) [15, 10] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second17 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [10, 17]) [17, 10] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 17]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second20 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [10, 20]) [20, 10] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 20]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second21 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [10, 21]) [21, 10] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [10, 26]) [26, 10] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [10, 27]) [27, 10] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [10, 30]) [30, 10] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [10, 31]) [31, 10] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [10, 63]) [63, 10] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [10, 95]) [95, 10] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [10, 111]) [111, 10] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [10, 127]) [127, 10] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [10, 159]) [159, 10] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [10, 175]) [175, 10] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [10, 191]) [191, 10] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second207 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [10, 207]) [207, 10] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [10, 223]) [223, 10] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [10, 239]) [239, 10] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [10, 255]) [255, 10] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [10]) [10] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [10] = [10, 11, 14, 15, 17, 20, 21, 26, 27, 30, 31, 63, 95, 111, 127, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second10
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second11
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second14
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second17
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second20
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second11 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [11, 11]) [11, 11] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 11]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second13 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [11, 13]) [13, 11] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 13]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second14 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [11, 14]) [14, 11] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 14]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [11, 15]) [15, 11] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second19 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [11, 19]) [19, 11] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second20 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [11, 20]) [20, 11] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 20]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [11, 23]) [23, 11] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [11, 25]) [25, 11] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [11, 26]) [26, 11] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [11, 27]) [27, 11] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [11, 29]) [29, 11] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [11, 30]) [30, 11] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [11, 31]) [31, 11] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [11, 63]) [63, 11] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [11, 95]) [95, 11] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [11, 111]) [111, 11] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [11, 127]) [127, 11] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [11, 159]) [159, 11] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [11, 175]) [175, 11] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [11, 191]) [191, 11] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second207 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [11, 207]) [207, 11] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [11, 223]) [223, 11] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [11, 239]) [239, 11] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [11, 255]) [255, 11] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [11]) [11] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [11] = [11, 13, 14, 15, 19, 20, 23, 25, 26, 27, 29, 30, 31, 63, 95, 111, 127, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second11
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second13
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second14
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second20
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second12 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [12, 12]) [12, 12] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 12]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second13 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [12, 13]) [13, 12] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 13]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second14 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [12, 14]) [14, 12] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 14]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [12, 15]) [15, 12] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second17 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [12, 17]) [17, 12] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 17]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second18 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [12, 18]) [18, 12] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 18]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second19 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [12, 19]) [19, 12] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [12, 28]) [28, 12] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [12, 29]) [29, 12] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [12, 30]) [30, 12] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [12, 31]) [31, 12] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [12, 63]) [63, 12] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [12, 95]) [95, 12] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [12, 111]) [111, 12] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [12, 127]) [127, 12] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [12, 159]) [159, 12] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [12, 175]) [175, 12] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [12, 191]) [191, 12] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second207 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [12, 207]) [207, 12] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [12, 223]) [223, 12] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [12, 239]) [239, 12] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [12, 255]) [255, 12] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [12]) [12] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [12] = [12, 13, 14, 15, 17, 18, 19, 28, 29, 30, 31, 63, 95, 111, 127, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second12
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second13
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second14
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second17
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second18
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second13 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [13, 13]) [13, 13] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 13]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second14 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [13, 14]) [14, 13] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 14]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [13, 15]) [15, 13] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second18 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [13, 18]) [18, 13] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 18]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second21 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [13, 21]) [21, 13] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [13, 23]) [23, 13] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [13, 25]) [25, 13] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [13, 27]) [27, 13] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [13, 28]) [28, 13] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [13, 29]) [29, 13] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [13, 30]) [30, 13] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [13, 31]) [31, 13] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [13, 63]) [63, 13] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [13, 95]) [95, 13] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [13, 111]) [111, 13] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [13, 127]) [127, 13] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [13, 159]) [159, 13] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [13, 175]) [175, 13] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [13, 191]) [191, 13] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second207 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [13, 207]) [207, 13] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [13, 223]) [223, 13] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [13, 239]) [239, 13] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [13, 255]) [255, 13] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [13]) [13] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [13] = [13, 14, 15, 18, 21, 23, 25, 27, 28, 29, 30, 31, 63, 95, 111, 127, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second13
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second14
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second18
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second14 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [14, 14]) [14, 14] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 14]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [14, 15]) [15, 14] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second17 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [14, 17]) [17, 14] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 17]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [14, 22]) [22, 14] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [14, 23]) [23, 14] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [14, 26]) [26, 14] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [14, 27]) [27, 14] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [14, 28]) [28, 14] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [14, 29]) [29, 14] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [14, 30]) [30, 14] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [14, 31]) [31, 14] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [14, 63]) [63, 14] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [14, 95]) [95, 14] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [14, 111]) [111, 14] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [14, 127]) [127, 14] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [14, 159]) [159, 14] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [14, 175]) [175, 14] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [14, 191]) [191, 14] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second207 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [14, 207]) [207, 14] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [14, 223]) [223, 14] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [14, 239]) [239, 14] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [14, 255]) [255, 14] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [14]) [14] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [14] = [14, 15, 17, 22, 23, 26, 27, 28, 29, 30, 31, 63, 95, 111, 127, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second14
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second17
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [15, 15]) [15, 15] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second19 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [15, 19]) [19, 15] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second21 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [15, 21]) [21, 15] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [15, 22]) [22, 15] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [15, 23]) [23, 15] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [15, 25]) [25, 15] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [15, 26]) [26, 15] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [15, 27]) [27, 15] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [15, 28]) [28, 15] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [15, 29]) [29, 15] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [15, 30]) [30, 15] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [15, 31]) [31, 15] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [15, 63]) [63, 15] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [15, 95]) [95, 15] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [15, 111]) [111, 15] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [15, 127]) [127, 15] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [15, 159]) [159, 15] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [15, 175]) [175, 15] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [15, 191]) [191, 15] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second207 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [15, 207]) [207, 15] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [15, 223]) [223, 15] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [15, 239]) [239, 15] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [15, 255]) [255, 15] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [15]) [15] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [15] = [15, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 63, 95, 111, 127, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First17Second17 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [17, 17]) [17, 17] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 17]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First17Second19 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [17, 19]) [19, 17] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First17Second21 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [17, 21]) [21, 17] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First17Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [17, 23]) [23, 17] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First17Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [17, 25]) [25, 17] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First17Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [17, 27]) [27, 17] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First17Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [17, 29]) [29, 17] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First17Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [17, 31]) [31, 17] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First17Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [17, 63]) [63, 17] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First17Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [17, 95]) [95, 17] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First17Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [17, 127]) [127, 17] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First17Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [17, 159]) [159, 17] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First17Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [17, 191]) [191, 17] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First17Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [17, 223]) [223, 17] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First17Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [17, 255]) [255, 17] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First17Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [17]) [17] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [17] = [17, 19, 21, 23, 25, 27, 29, 31, 63, 95, 127, 159, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First17Second17
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First17Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First17Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First17Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First17Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First17Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First17Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First17Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First17Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First17Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First17Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First17Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First17Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First17Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First17Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First17Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First18Second18 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [18, 18]) [18, 18] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 18]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First18Second19 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [18, 19]) [19, 18] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First18Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [18, 22]) [22, 18] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First18Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [18, 23]) [23, 18] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First18Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [18, 26]) [26, 18] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First18Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [18, 27]) [27, 18] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First18Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [18, 30]) [30, 18] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First18Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [18, 31]) [31, 18] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First18Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [18, 63]) [63, 18] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First18Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [18, 95]) [95, 18] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First18Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [18, 127]) [127, 18] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First18Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [18, 159]) [159, 18] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First18Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [18, 191]) [191, 18] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First18Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [18, 223]) [223, 18] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First18Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [18, 255]) [255, 18] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First18Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [18]) [18] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [18] = [18, 19, 22, 23, 26, 27, 30, 31, 63, 95, 127, 159, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First18Second18
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First18Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First18Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First18Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First18Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First18Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First18Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First18Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First18Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First18Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First18Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First18Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First18Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First18Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First18Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First18Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second19 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [19, 19]) [19, 19] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second21 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [19, 21]) [21, 19] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [19, 22]) [22, 19] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [19, 23]) [23, 19] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [19, 25]) [25, 19] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [19, 26]) [26, 19] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [19, 27]) [27, 19] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [19, 29]) [29, 19] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [19, 30]) [30, 19] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [19, 31]) [31, 19] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [19, 63]) [63, 19] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [19, 95]) [95, 19] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [19, 111]) [111, 19] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [19, 127]) [127, 19] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [19, 159]) [159, 19] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [19, 175]) [175, 19] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [19, 191]) [191, 19] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second207 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [19, 207]) [207, 19] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [19, 223]) [223, 19] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [19, 239]) [239, 19] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [19, 255]) [255, 19] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [19]) [19] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [19] = [19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 63, 95, 111, 127, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First20Second20 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [20, 20]) [20, 20] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 20]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First20Second21 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [20, 21]) [21, 20] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First20Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [20, 22]) [22, 20] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First20Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [20, 23]) [23, 20] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First20Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [20, 28]) [28, 20] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First20Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [20, 29]) [29, 20] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First20Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [20, 30]) [30, 20] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First20Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [20, 31]) [31, 20] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First20Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [20, 63]) [63, 20] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First20Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [20, 95]) [95, 20] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First20Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [20, 127]) [127, 20] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First20Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [20, 159]) [159, 20] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First20Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [20, 191]) [191, 20] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First20Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [20, 223]) [223, 20] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First20Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [20, 255]) [255, 20] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First20Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [20]) [20] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [20] = [20, 21, 22, 23, 28, 29, 30, 31, 63, 95, 127, 159, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First20Second20
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First20Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First20Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First20Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First20Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First20Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First20Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First20Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First20Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First20Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First20Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First20Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First20Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First20Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First20Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First20Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second21 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [21, 21]) [21, 21] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [21, 22]) [22, 21] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [21, 23]) [23, 21] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [21, 25]) [25, 21] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [21, 27]) [27, 21] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [21, 28]) [28, 21] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [21, 29]) [29, 21] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [21, 30]) [30, 21] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [21, 31]) [31, 21] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [21, 63]) [63, 21] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [21, 95]) [95, 21] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [21, 111]) [111, 21] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [21, 127]) [127, 21] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [21, 159]) [159, 21] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [21, 175]) [175, 21] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [21, 191]) [191, 21] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second207 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [21, 207]) [207, 21] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [21, 223]) [223, 21] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [21, 239]) [239, 21] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [21, 255]) [255, 21] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [21]) [21] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [21] = [21, 22, 23, 25, 27, 28, 29, 30, 31, 63, 95, 111, 127, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [22, 22]) [22, 22] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [22, 23]) [23, 22] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [22, 26]) [26, 22] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [22, 27]) [27, 22] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [22, 28]) [28, 22] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [22, 29]) [29, 22] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [22, 30]) [30, 22] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [22, 31]) [31, 22] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [22, 63]) [63, 22] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [22, 95]) [95, 22] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [22, 111]) [111, 22] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [22, 127]) [127, 22] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [22, 159]) [159, 22] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [22, 175]) [175, 22] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [22, 191]) [191, 22] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Second207 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [22, 207]) [207, 22] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [22, 223]) [223, 22] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [22, 239]) [239, 22] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [22, 255]) [255, 22] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [22]) [22] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [22] = [22, 23, 26, 27, 28, 29, 30, 31, 63, 95, 111, 127, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [23, 23]) [23, 23] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [23, 25]) [25, 23] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [23, 26]) [26, 23] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [23, 27]) [27, 23] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [23, 28]) [28, 23] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [23, 29]) [29, 23] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [23, 30]) [30, 23] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [23, 31]) [31, 23] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [23, 63]) [63, 23] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [23, 95]) [95, 23] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [23, 111]) [111, 23] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [23, 127]) [127, 23] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [23, 159]) [159, 23] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [23, 175]) [175, 23] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [23, 191]) [191, 23] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Second207 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [23, 207]) [207, 23] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [23, 223]) [223, 23] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [23, 239]) [239, 23] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [23, 255]) [255, 23] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [23]) [23] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [23] = [23, 25, 26, 27, 28, 29, 30, 31, 63, 95, 111, 127, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First24Second24 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [24, 24]) [24, 24] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 24]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First24Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [24, 25]) [25, 24] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First24Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [24, 26]) [26, 24] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First24Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [24, 27]) [27, 24] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First24Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [24, 28]) [28, 24] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First24Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [24, 29]) [29, 24] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First24Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [24, 30]) [30, 24] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First24Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [24, 31]) [31, 24] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First24Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [24, 63]) [63, 24] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First24Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [24, 95]) [95, 24] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First24Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [24, 127]) [127, 24] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First24Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [24, 159]) [159, 24] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First24Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [24, 191]) [191, 24] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First24Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [24, 223]) [223, 24] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First24Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [24, 255]) [255, 24] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First24Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [24]) [24] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [24] = [24, 25, 26, 27, 28, 29, 30, 31, 63, 95, 127, 159, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First24Second24
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First24Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First24Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First24Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First24Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First24Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First24Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First24Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First24Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First24Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First24Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First24Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First24Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First24Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First24Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First24Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First25Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [25, 25]) [25, 25] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First25Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [25, 26]) [26, 25] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First25Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [25, 27]) [27, 25] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First25Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [25, 28]) [28, 25] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First25Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [25, 29]) [29, 25] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First25Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [25, 30]) [30, 25] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First25Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [25, 31]) [31, 25] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First25Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [25, 63]) [63, 25] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First25Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [25, 95]) [95, 25] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First25Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [25, 111]) [111, 25] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First25Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [25, 127]) [127, 25] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First25Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [25, 159]) [159, 25] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First25Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [25, 175]) [175, 25] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First25Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [25, 191]) [191, 25] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First25Second207 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [25, 207]) [207, 25] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First25Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [25, 223]) [223, 25] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First25Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [25, 239]) [239, 25] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First25Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [25, 255]) [255, 25] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First25Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [25]) [25] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [25] = [25, 26, 27, 28, 29, 30, 31, 63, 95, 111, 127, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First25Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First25Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First25Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First25Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First25Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First25Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First25Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First25Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First25Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First25Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First25Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First25Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First25Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First25Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First25Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First25Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First25Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First25Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First25Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First26Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [26, 26]) [26, 26] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First26Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [26, 27]) [27, 26] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First26Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [26, 28]) [28, 26] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First26Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [26, 29]) [29, 26] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First26Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [26, 30]) [30, 26] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First26Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [26, 31]) [31, 26] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First26Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [26, 63]) [63, 26] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First26Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [26, 95]) [95, 26] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First26Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [26, 111]) [111, 26] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First26Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [26, 127]) [127, 26] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First26Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [26, 159]) [159, 26] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First26Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [26, 175]) [175, 26] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First26Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [26, 191]) [191, 26] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First26Second207 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [26, 207]) [207, 26] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First26Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [26, 223]) [223, 26] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First26Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [26, 239]) [239, 26] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First26Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [26, 255]) [255, 26] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First26Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [26]) [26] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [26] = [26, 27, 28, 29, 30, 31, 63, 95, 111, 127, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First26Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First26Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First26Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First26Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First26Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First26Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First26Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First26Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First26Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First26Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First26Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First26Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First26Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First26Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First26Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First26Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First26Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First26Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First27Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [27, 27]) [27, 27] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First27Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [27, 28]) [28, 27] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First27Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [27, 29]) [29, 27] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First27Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [27, 30]) [30, 27] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First27Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [27, 31]) [31, 27] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First27Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [27, 63]) [63, 27] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First27Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [27, 95]) [95, 27] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First27Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [27, 111]) [111, 27] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First27Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [27, 127]) [127, 27] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First27Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [27, 159]) [159, 27] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First27Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [27, 175]) [175, 27] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First27Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [27, 191]) [191, 27] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First27Second207 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [27, 207]) [207, 27] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First27Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [27, 223]) [223, 27] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First27Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [27, 239]) [239, 27] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First27Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [27, 255]) [255, 27] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First27Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [27]) [27] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [27] = [27, 28, 29, 30, 31, 63, 95, 111, 127, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First27Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First27Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First27Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First27Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First27Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First27Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First27Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First27Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First27Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First27Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First27Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First27Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First27Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First27Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First27Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First27Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First27Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First28Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [28, 28]) [28, 28] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First28Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [28, 29]) [29, 28] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First28Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [28, 30]) [30, 28] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First28Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [28, 31]) [31, 28] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First28Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [28, 63]) [63, 28] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First28Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [28, 95]) [95, 28] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First28Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [28, 111]) [111, 28] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First28Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [28, 127]) [127, 28] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First28Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [28, 159]) [159, 28] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First28Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [28, 175]) [175, 28] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First28Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [28, 191]) [191, 28] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First28Second207 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [28, 207]) [207, 28] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First28Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [28, 223]) [223, 28] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First28Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [28, 239]) [239, 28] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First28Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [28, 255]) [255, 28] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First28Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [28]) [28] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [28] = [28, 29, 30, 31, 63, 95, 111, 127, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First28Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First28Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First28Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First28Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First28Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First28Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First28Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First28Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First28Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First28Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First28Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First28Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First28Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First28Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First28Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First28Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First29Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [29, 29]) [29, 29] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First29Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [29, 30]) [30, 29] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First29Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [29, 31]) [31, 29] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First29Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [29, 63]) [63, 29] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First29Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [29, 95]) [95, 29] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First29Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [29, 111]) [111, 29] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First29Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [29, 127]) [127, 29] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First29Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [29, 159]) [159, 29] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First29Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [29, 175]) [175, 29] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First29Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [29, 191]) [191, 29] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First29Second207 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [29, 207]) [207, 29] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First29Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [29, 223]) [223, 29] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First29Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [29, 239]) [239, 29] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First29Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [29, 255]) [255, 29] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First29Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [29]) [29] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [29] = [29, 30, 31, 63, 95, 111, 127, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First29Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First29Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First29Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First29Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First29Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First29Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First29Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First29Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First29Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First29Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First29Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First29Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First29Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First29Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First29Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First30Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [30, 30]) [30, 30] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First30Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [30, 31]) [31, 30] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First30Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [30, 63]) [63, 30] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First30Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [30, 95]) [95, 30] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First30Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [30, 111]) [111, 30] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First30Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [30, 127]) [127, 30] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First30Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [30, 159]) [159, 30] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First30Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [30, 175]) [175, 30] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First30Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [30, 191]) [191, 30] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First30Second207 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [30, 207]) [207, 30] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First30Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [30, 223]) [223, 30] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First30Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [30, 239]) [239, 30] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First30Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [30, 255]) [255, 30] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First30Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [30]) [30] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [30] = [30, 31, 63, 95, 111, 127, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First30Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First30Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First30Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First30Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First30Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First30Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First30Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First30Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First30Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First30Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First30Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First30Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First30Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First30Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First31Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [31, 31]) [31, 31] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First31Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [31, 63]) [63, 31] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First31Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [31, 95]) [95, 31] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First31Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [31, 111]) [111, 31] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First31Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [31, 127]) [127, 31] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First31Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [31, 159]) [159, 31] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First31Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [31, 175]) [175, 31] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First31Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [31, 191]) [191, 31] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First31Second207 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [31, 207]) [207, 31] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First31Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [31, 223]) [223, 31] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First31Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [31, 239]) [239, 31] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First31Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [31, 255]) [255, 31] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First31Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [31]) [31] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [31] = [31, 63, 95, 111, 127, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First31Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First31Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First31Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First31Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First31Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First31Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First31Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First31Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First31Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First31Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First31Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First31Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First31Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First63Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [63, 63]) [63, 63] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First63Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [63, 95]) [95, 63] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First63Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [63, 127]) [127, 63] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First63Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [63, 159]) [159, 63] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First63Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [63, 191]) [191, 63] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First63Second207 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [63, 207]) [207, 63] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First63Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [63, 223]) [223, 63] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First63Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [63, 255]) [255, 63] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First63Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [63]) [63] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [63] = [63, 95, 127, 159, 191, 207, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First63Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First63Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First63Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First63Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First63Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First63Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First63Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First63Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First63Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First95Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [95, 95]) [95, 95] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First95Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [95, 127]) [127, 95] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First95Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [95, 159]) [159, 95] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First95Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [95, 175]) [175, 95] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First95Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [95, 191]) [191, 95] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First95Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [95, 223]) [223, 95] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First95Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [95, 255]) [255, 95] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First95Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [95]) [95] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [95] = [95, 127, 159, 175, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First95Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First95Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First95Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First95Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First95Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First95Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First95Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First95Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First111Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [111, 111]) [111, 111] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [111, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First111Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [111, 127]) [127, 111] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [111, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First111Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [111, 159]) [159, 111] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [111, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First111Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [111, 239]) [239, 111] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [111, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First111Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [111, 255]) [255, 111] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [111, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First111Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [111]) [111] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [111] = [111, 127, 159, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First111Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First111Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First111Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First111Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First111Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First111Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First127Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [127, 127]) [127, 127] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [127, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First127Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [127, 159]) [159, 127] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [127, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First127Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [127, 191]) [191, 127] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [127, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First127Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [127, 223]) [223, 127] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [127, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First127Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [127, 239]) [239, 127] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [127, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First127Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [127, 255]) [255, 127] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [127, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First127Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [127]) [127] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [127] = [127, 159, 191, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First127Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First127Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First127Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First127Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First127Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First127Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First127Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First159Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [159, 159]) [159, 159] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [159, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First159Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [159, 191]) [191, 159] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [159, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First159Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [159, 223]) [223, 159] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [159, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First159Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [159, 255]) [255, 159] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [159, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First159Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [159]) [159] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [159] = [159, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First159Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First159Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First159Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First159Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First159Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First175Second175 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [175, 175]) [175, 175] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [175, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First175Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [175, 191]) [191, 175] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [175, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First175Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [175, 239]) [239, 175] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [175, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First175Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [175, 255]) [255, 175] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [175, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First175Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [175]) [175] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [175] = [175, 191, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First175Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First175Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First175Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First175Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First175Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First191Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [191, 191]) [191, 191] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [191, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First191Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [191, 223]) [223, 191] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [191, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First191Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [191, 239]) [239, 191] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [191, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First191Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [191, 255]) [255, 191] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [191, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First191Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [191]) [191] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [191] = [191, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First191Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First191Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First191Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First191Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First191Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First207Second207 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [207, 207]) [207, 207] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [207, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First207Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [207, 223]) [223, 207] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [207, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First207Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [207, 239]) [239, 207] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [207, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First207Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [207, 255]) [255, 207] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [207, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First207Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [207]) [207] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [207] = [207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First207Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First207Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First207Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First207Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First207Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First223Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [223, 223]) [223, 223] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [223, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First223Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [223, 239]) [239, 223] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [223, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First223Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [223, 255]) [255, 223] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [223, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First223Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [223]) [223] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [223] = [223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First223Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First223Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First223Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First223Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First239Second239 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [239, 239]) [239, 239] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [239, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First239Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [239, 255]) [255, 239] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [239, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First239Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [239]) [239] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [239] = [239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First239Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First239Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First239Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First255Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [255, 255]) [255, 255] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [255, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First255Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [255]) [255] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15After [255] = [255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First255Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First255Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache 4 FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Options [] FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro first present
  change first ∈ [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 63, 95, 111, 127, 159, 175, 191, 207, 223, 239, 255] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First3Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First5Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First6Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First7Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First9Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First10Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First11Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First12Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First13Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First14Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First15Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First17Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First18Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First19Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First20Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First21Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First22Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First23Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First24Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First25Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First26Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First27Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First28Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First29Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First30Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First31Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First63Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First95Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First111Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First127Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First159Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First175Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First191Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First207Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First223Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First239Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15First255Scanned

theorem FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Verified
    (witnesses : List RankPrefixWitness) :
    scanFilteredLast (commonCache FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Lower) 4 (upperChoices FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Lower) []
      (fun upper => rankPrefixRejects witnesses upper ||
        prunedMixedLeaf 8 12 (lowDimensionalPairPartitionCheck 2 12)
          lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Prepare upper) FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Lower upper) = true := by
  rw [FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Cache_eq, FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Options_eq]
  refine scanFilteredLast_mono (fun upper accepted => ?_) FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Scanned
  rcases Bool.or_eq_true_iff.mp accepted with archived | accepted
  · exact Bool.or_eq_true_iff.mpr (Or.inr (FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Archive_sound archived))
  unfold FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Check at accepted
  unfold prunedMixedLeaf
  simp only [noPrincipalUpper_eq_list]
  simp only [Bool.or_eq_true_iff] at accepted ⊢
  grind

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop15_15_15Verified

end FiniteTopology.HighTarget
