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

def FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Lower : Rows := [0, 0, 0, 0, 0, 3, 3, 13]

def FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Options : List Nat := [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 71, 75, 79, 83, 87, 91, 95, 99, 103, 107, 111, 115, 119, 123, 127, 143, 157, 159, 175, 191, 207, 223, 239, 255]

def FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache : Array Bool := #[false, true, true, false, true, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Options_eq : upperChoices FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Lower = FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Options := by
  decide +kernel

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache_eq : commonCache FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Lower = FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache := by
  decide +kernel

def FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Following (options : List Nat) (chosen : Nat) : List Nat :=
  options.filter fun later => decide (chosen ≤ later) && compatible FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache chosen later

def FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After (prior : Rows) : List Nat :=
  prior.foldl FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Following FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Options

def FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check (upper : Rows) : Bool :=
  !(twiceCovered 8 (upper.foldl addCoverage (0,0))) ||
    let above := transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Lower ++ upper)
    !(noPrincipalUpperList 12 above) || lowDimensionalPairPartitionCheck 2 12 above

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache_eq
#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Options_eq

def FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Prepare : Rows → RelabelLower
  | [39, 91, 175, 223] => ⟨8, [0, 0, 0, 0, 0, 3, 3, 13], [[0, 1, 2, 3, 4, 5, 6, 7]]⟩
  | [39, 91, 191, 207] => ⟨8, [0, 0, 0, 0, 0, 3, 3, 13], [[0, 1, 2, 3, 4, 5, 6, 7]]⟩
  | [43, 87, 175, 223] => ⟨8, [0, 0, 0, 0, 0, 3, 3, 13], [[0, 1, 3, 2, 4, 5, 6, 7]]⟩
  | [43, 87, 191, 207] => ⟨8, [0, 0, 0, 0, 0, 3, 3, 13], [[0, 1, 3, 2, 4, 5, 6, 7]]⟩
  | [47, 83, 175, 223] => ⟨8, [0, 0, 0, 0, 0, 3, 3, 13], [[0, 1, 2, 3, 4, 5, 6, 7]]⟩
  | [51, 79, 191, 207] => ⟨8, [0, 0, 0, 0, 0, 3, 3, 13], [[0, 1, 2, 3, 4, 6, 5, 7]]⟩
  | [55, 75, 175, 223] => ⟨8, [0, 0, 0, 0, 0, 3, 3, 13], [[0, 1, 3, 2, 4, 6, 5, 7]]⟩
  | [55, 75, 191, 207] => ⟨8, [0, 0, 0, 0, 0, 3, 3, 13], [[0, 1, 3, 2, 4, 6, 5, 7]]⟩
  | [59, 71, 175, 223] => ⟨8, [0, 0, 0, 0, 0, 3, 3, 13], [[0, 1, 2, 3, 4, 6, 5, 7]]⟩
  | [59, 71, 191, 207] => ⟨8, [0, 0, 0, 0, 0, 3, 3, 13], [[0, 1, 2, 3, 4, 6, 5, 7]]⟩
  | _ => ⟨8, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Lower, [List.range 8]⟩

def FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13ArchiveKeys : List Rows := [[39, 91, 175, 223], [39, 91, 191, 207], [43, 87, 175, 223], [43, 87, 191, 207], [47, 83, 175, 223], [51, 79, 191, 207], [55, 75, 175, 223], [55, 75, 191, 207], [59, 71, 175, 223], [59, 71, 191, 207]]

def FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Archived (upper : Rows) : Bool :=
  FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13ArchiveKeys.any (fun row => upper == row)

def FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck (upper : Rows) : Bool :=
  FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Archived upper || FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check upper

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Route0 : matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Prepare [39, 91, 175, 223]) [39, 91, 175, 223] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Lower ++ [39, 91, 175, 223])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Prepare [39, 91, 175, 223]) [39, 91, 175, 223] = some ⟨49, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 49 = some [4064, 3936, 3456, 3712, 2560, 1280, 2560, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Route1 : matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Prepare [39, 91, 191, 207]) [39, 91, 191, 207] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Lower ++ [39, 91, 191, 207])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Prepare [39, 91, 191, 207]) [39, 91, 191, 207] = some ⟨50, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 50 = some [4064, 3936, 3456, 3712, 1536, 1280, 2560, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Route2 : matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Prepare [43, 87, 175, 223]) [43, 87, 175, 223] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Lower ++ [43, 87, 175, 223])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Prepare [43, 87, 175, 223]) [43, 87, 175, 223] = some ⟨49, #[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 49 = some [4064, 3936, 3456, 3712, 2560, 1280, 2560, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Route3 : matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Prepare [43, 87, 191, 207]) [43, 87, 191, 207] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Lower ++ [43, 87, 191, 207])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Prepare [43, 87, 191, 207]) [43, 87, 191, 207] = some ⟨50, #[0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 50 = some [4064, 3936, 3456, 3712, 1536, 1280, 2560, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Route4 : matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Prepare [47, 83, 175, 223]) [47, 83, 175, 223] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Lower ++ [47, 83, 175, 223])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Prepare [47, 83, 175, 223]) [47, 83, 175, 223] = some ⟨51, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 51 = some [4064, 3936, 3456, 3456, 2560, 1280, 2560, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Route5 : matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Prepare [51, 79, 191, 207]) [51, 79, 191, 207] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Lower ++ [51, 79, 191, 207])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Prepare [51, 79, 191, 207]) [51, 79, 191, 207] = some ⟨51, #[0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 11, 10]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 51 = some [4064, 3936, 3456, 3456, 2560, 1280, 2560, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Route6 : matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Prepare [55, 75, 175, 223]) [55, 75, 175, 223] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Lower ++ [55, 75, 175, 223])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Prepare [55, 75, 175, 223]) [55, 75, 175, 223] = some ⟨50, #[0, 1, 3, 2, 4, 6, 5, 7, 9, 8, 11, 10]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 50 = some [4064, 3936, 3456, 3712, 1536, 1280, 2560, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Route7 : matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Prepare [55, 75, 191, 207]) [55, 75, 191, 207] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Lower ++ [55, 75, 191, 207])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Prepare [55, 75, 191, 207]) [55, 75, 191, 207] = some ⟨49, #[0, 1, 3, 2, 4, 6, 5, 7, 9, 8, 11, 10]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 49 = some [4064, 3936, 3456, 3712, 2560, 1280, 2560, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Route8 : matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Prepare [59, 71, 175, 223]) [59, 71, 175, 223] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Lower ++ [59, 71, 175, 223])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Prepare [59, 71, 175, 223]) [59, 71, 175, 223] = some ⟨50, #[0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 11, 10]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 50 = some [4064, 3936, 3456, 3712, 1536, 1280, 2560, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Route9 : matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Prepare [59, 71, 191, 207]) [59, 71, 191, 207] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Lower ++ [59, 71, 191, 207])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Prepare [59, 71, 191, 207]) [59, 71, 191, 207] = some ⟨49, #[0, 1, 2, 3, 4, 6, 5, 7, 9, 8, 11, 10]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 49 = some [4064, 3936, 3456, 3712, 2560, 1280, 2560, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Archive_sound {upper : Rows} (matched : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Archived upper = true) : prunedMixedLeaf 8 12 (lowDimensionalPairPartitionCheck 2 12) lowDim534IndexedBank
      (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Prepare upper) FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Lower upper = true := by
  obtain ⟨candidate, present, equal⟩ := List.any_eq_true.mp matched
  have equation : upper = candidate := beq_iff_eq.mp equal
  subst upper
  simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13ArchiveKeys, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Route0, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Route1, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Route2, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Route3, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Route4, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Route5, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Route6, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Route7, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Route8, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Route9, Bool.true_or, Bool.or_true]

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Archive_sound

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second3 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 3]) [3, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 3]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second7 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 7]) [7, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 7]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second11 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 11]) [11, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 11]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second12 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 12]) [12, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 12]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second15 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 15]) [15, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second19 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 19]) [19, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second20 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 20]) [20, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 20]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second23 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 23]) [23, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second24 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 24]) [24, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 24]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second27 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 27]) [27, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second28 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 28]) [28, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second31 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 31]) [31, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second39 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 39]) [39, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second43 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 43]) [43, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second47 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 47]) [47, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second51 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 51]) [51, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second55 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 55]) [55, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second59 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 59]) [59, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second63 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 63]) [63, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second71 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 71]) [71, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second75 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 75]) [75, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second79 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 79]) [79, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second83 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 83]) [83, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second87 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 87]) [87, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second91 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 91]) [91, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 95]) [95, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second99 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 99]) [99, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 99]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second103 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 103]) [103, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second107 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 107]) [107, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second111 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 111]) [111, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second115 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 115]) [115, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 119]) [119, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 123]) [123, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 127]) [127, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 143]) [143, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 159]) [159, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 175]) [175, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 191]) [191, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 207]) [207, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 223]) [223, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 239]) [239, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3, 255]) [255, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3]) [3] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [3] = [3, 7, 11, 12, 15, 19, 20, 23, 24, 27, 28, 31, 39, 43, 47, 51, 55, 59, 63, 71, 75, 79, 83, 87, 91, 95, 99, 103, 107, 111, 115, 119, 123, 127, 143, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second3
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second7
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second11
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second12
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second20
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second24
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second99
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second5 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [5, 5]) [5, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 5]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second7 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [5, 7]) [7, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 7]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second10 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [5, 10]) [10, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 10]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second13 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [5, 13]) [13, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 13]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second15 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [5, 15]) [15, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second18 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [5, 18]) [18, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 18]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second21 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [5, 21]) [21, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second23 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [5, 23]) [23, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second24 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [5, 24]) [24, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 24]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second26 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [5, 26]) [26, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second29 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [5, 29]) [29, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second31 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [5, 31]) [31, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second39 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [5, 39]) [39, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second47 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [5, 47]) [47, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second55 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [5, 55]) [55, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second63 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [5, 63]) [63, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second71 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [5, 71]) [71, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second79 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [5, 79]) [79, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second87 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [5, 87]) [87, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [5, 95]) [95, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second103 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [5, 103]) [103, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second111 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [5, 111]) [111, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [5, 119]) [119, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [5, 127]) [127, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [5, 143]) [143, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [5, 157]) [157, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [5, 159]) [159, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [5, 175]) [175, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [5, 191]) [191, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [5, 207]) [207, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [5, 223]) [223, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [5, 239]) [239, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [5, 255]) [255, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [5]) [5] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [5] = [5, 7, 10, 13, 15, 18, 21, 23, 24, 26, 29, 31, 39, 47, 55, 63, 71, 79, 87, 95, 103, 111, 119, 127, 143, 157, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second5
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second7
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second10
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second13
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second18
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second24
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second6 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [6, 6]) [6, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 6]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second7 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [6, 7]) [7, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 7]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second9 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [6, 9]) [9, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 9]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second14 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [6, 14]) [14, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 14]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second15 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [6, 15]) [15, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second17 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [6, 17]) [17, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 17]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second22 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [6, 22]) [22, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second23 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [6, 23]) [23, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second24 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [6, 24]) [24, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 24]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second25 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [6, 25]) [25, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second30 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [6, 30]) [30, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second31 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [6, 31]) [31, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second39 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [6, 39]) [39, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second47 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [6, 47]) [47, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second55 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [6, 55]) [55, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second63 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [6, 63]) [63, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second71 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [6, 71]) [71, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second79 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [6, 79]) [79, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second87 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [6, 87]) [87, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [6, 95]) [95, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second103 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [6, 103]) [103, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second111 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [6, 111]) [111, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [6, 119]) [119, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [6, 127]) [127, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [6, 143]) [143, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [6, 159]) [159, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [6, 175]) [175, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [6, 191]) [191, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [6, 207]) [207, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [6, 223]) [223, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [6, 239]) [239, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [6, 255]) [255, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [6]) [6] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [6] = [6, 7, 9, 14, 15, 17, 22, 23, 24, 25, 30, 31, 39, 47, 55, 63, 71, 79, 87, 95, 103, 111, 119, 127, 143, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second6
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second7
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second9
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second14
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second17
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second24
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second7 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 7]) [7, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 7]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second11 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 11]) [11, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 11]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second13 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 13]) [13, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 13]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second14 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 14]) [14, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 14]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second15 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 15]) [15, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second19 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 19]) [19, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second21 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 21]) [21, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second22 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 22]) [22, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second23 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 23]) [23, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second24 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 24]) [24, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 24]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second27 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 27]) [27, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second29 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 29]) [29, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second30 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 30]) [30, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second31 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 31]) [31, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second39 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 39]) [39, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second43 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 43]) [43, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second47 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 47]) [47, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second51 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 51]) [51, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second55 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 55]) [55, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second59 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 59]) [59, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second63 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 63]) [63, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second71 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 71]) [71, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second75 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 75]) [75, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second79 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 79]) [79, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second83 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 83]) [83, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second87 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 87]) [87, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second91 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 91]) [91, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 95]) [95, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second99 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 99]) [99, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 99]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second103 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 103]) [103, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second107 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 107]) [107, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second111 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 111]) [111, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second115 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 115]) [115, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 119]) [119, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 123]) [123, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 127]) [127, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 143]) [143, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 157]) [157, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 159]) [159, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 175]) [175, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 191]) [191, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 207]) [207, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 223]) [223, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 239]) [239, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7, 255]) [255, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7]) [7] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [7] = [7, 11, 13, 14, 15, 19, 21, 22, 23, 24, 27, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 71, 75, 79, 83, 87, 91, 95, 99, 103, 107, 111, 115, 119, 123, 127, 143, 157, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second7
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second11
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second13
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second14
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second24
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second99
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second9 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [9, 9]) [9, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 9]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second11 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [9, 11]) [11, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 11]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second13 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [9, 13]) [13, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 13]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second15 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [9, 15]) [15, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second18 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [9, 18]) [18, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 18]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second20 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [9, 20]) [20, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 20]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second22 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [9, 22]) [22, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second25 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [9, 25]) [25, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second27 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [9, 27]) [27, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second29 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [9, 29]) [29, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second31 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [9, 31]) [31, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second43 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [9, 43]) [43, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second47 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [9, 47]) [47, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second59 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [9, 59]) [59, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second63 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [9, 63]) [63, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second75 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [9, 75]) [75, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second79 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [9, 79]) [79, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second91 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [9, 91]) [91, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [9, 95]) [95, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second107 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [9, 107]) [107, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second111 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [9, 111]) [111, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [9, 123]) [123, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [9, 127]) [127, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [9, 143]) [143, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [9, 157]) [157, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [9, 159]) [159, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [9, 175]) [175, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [9, 191]) [191, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [9, 207]) [207, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [9, 223]) [223, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [9, 239]) [239, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [9, 255]) [255, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [9]) [9] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [9] = [9, 11, 13, 15, 18, 20, 22, 25, 27, 29, 31, 43, 47, 59, 63, 75, 79, 91, 95, 107, 111, 123, 127, 143, 157, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second9
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second11
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second13
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second18
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second20
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second10 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [10, 10]) [10, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 10]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second11 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [10, 11]) [11, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 11]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second14 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [10, 14]) [14, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 14]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second15 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [10, 15]) [15, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second17 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [10, 17]) [17, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 17]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second20 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [10, 20]) [20, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 20]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second21 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [10, 21]) [21, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second26 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [10, 26]) [26, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second27 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [10, 27]) [27, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second30 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [10, 30]) [30, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second31 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [10, 31]) [31, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second43 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [10, 43]) [43, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second47 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [10, 47]) [47, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second59 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [10, 59]) [59, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second63 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [10, 63]) [63, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second75 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [10, 75]) [75, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second79 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [10, 79]) [79, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second91 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [10, 91]) [91, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [10, 95]) [95, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second107 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [10, 107]) [107, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second111 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [10, 111]) [111, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [10, 123]) [123, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [10, 127]) [127, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [10, 143]) [143, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [10, 159]) [159, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [10, 175]) [175, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [10, 191]) [191, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [10, 207]) [207, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [10, 223]) [223, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [10, 239]) [239, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [10, 255]) [255, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [10]) [10] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [10] = [10, 11, 14, 15, 17, 20, 21, 26, 27, 30, 31, 43, 47, 59, 63, 75, 79, 91, 95, 107, 111, 123, 127, 143, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second10
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second11
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second14
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second17
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second20
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second11 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 11]) [11, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 11]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second13 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 13]) [13, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 13]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second14 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 14]) [14, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 14]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second15 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 15]) [15, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second19 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 19]) [19, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second20 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 20]) [20, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 20]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second23 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 23]) [23, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second25 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 25]) [25, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second26 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 26]) [26, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second27 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 27]) [27, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second29 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 29]) [29, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second30 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 30]) [30, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second31 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 31]) [31, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second39 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 39]) [39, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second43 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 43]) [43, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second47 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 47]) [47, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second51 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 51]) [51, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second55 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 55]) [55, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second59 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 59]) [59, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second63 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 63]) [63, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second71 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 71]) [71, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second75 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 75]) [75, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second79 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 79]) [79, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second83 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 83]) [83, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second87 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 87]) [87, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second91 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 91]) [91, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 95]) [95, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second99 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 99]) [99, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 99]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second103 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 103]) [103, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second107 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 107]) [107, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second111 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 111]) [111, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second115 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 115]) [115, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 119]) [119, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 123]) [123, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 127]) [127, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 143]) [143, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 157]) [157, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 159]) [159, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 175]) [175, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 191]) [191, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 207]) [207, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 223]) [223, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 239]) [239, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11, 255]) [255, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11]) [11] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [11] = [11, 13, 14, 15, 19, 20, 23, 25, 26, 27, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 71, 75, 79, 83, 87, 91, 95, 99, 103, 107, 111, 115, 119, 123, 127, 143, 157, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second11
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second13
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second14
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second20
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second99
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second12 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [12, 12]) [12, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 12]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second13 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [12, 13]) [13, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 13]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second14 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [12, 14]) [14, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 14]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second15 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [12, 15]) [15, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second17 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [12, 17]) [17, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 17]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second18 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [12, 18]) [18, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 18]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second19 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [12, 19]) [19, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second28 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [12, 28]) [28, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second29 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [12, 29]) [29, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second30 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [12, 30]) [30, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second31 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [12, 31]) [31, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second47 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [12, 47]) [47, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second51 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [12, 51]) [51, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second63 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [12, 63]) [63, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second79 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [12, 79]) [79, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second83 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [12, 83]) [83, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [12, 95]) [95, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second99 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [12, 99]) [99, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 99]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second111 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [12, 111]) [111, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second115 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [12, 115]) [115, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [12, 127]) [127, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [12, 143]) [143, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [12, 157]) [157, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [12, 159]) [159, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [12, 175]) [175, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [12, 191]) [191, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [12, 207]) [207, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [12, 223]) [223, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [12, 239]) [239, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [12, 255]) [255, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [12]) [12] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [12] = [12, 13, 14, 15, 17, 18, 19, 28, 29, 30, 31, 47, 51, 63, 79, 83, 95, 99, 111, 115, 127, 143, 157, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second12
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second13
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second14
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second17
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second18
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second99
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second13 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13, 13]) [13, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 13]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second14 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13, 14]) [14, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 14]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second15 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13, 15]) [15, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second18 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13, 18]) [18, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 18]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second21 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13, 21]) [21, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second23 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13, 23]) [23, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second25 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13, 25]) [25, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second27 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13, 27]) [27, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second28 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13, 28]) [28, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second29 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13, 29]) [29, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second30 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13, 30]) [30, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second31 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13, 31]) [31, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second39 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13, 39]) [39, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second43 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13, 43]) [43, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second47 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13, 47]) [47, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second55 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13, 55]) [55, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second59 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13, 59]) [59, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second63 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13, 63]) [63, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second71 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13, 71]) [71, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second75 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13, 75]) [75, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second79 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13, 79]) [79, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second87 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13, 87]) [87, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second91 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13, 91]) [91, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13, 95]) [95, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second103 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13, 103]) [103, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second107 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13, 107]) [107, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second111 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13, 111]) [111, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13, 119]) [119, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13, 123]) [123, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13, 127]) [127, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13, 143]) [143, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13, 157]) [157, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13, 159]) [159, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13, 175]) [175, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13, 191]) [191, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13, 207]) [207, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13, 223]) [223, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13, 239]) [239, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13, 255]) [255, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13]) [13] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [13] = [13, 14, 15, 18, 21, 23, 25, 27, 28, 29, 30, 31, 39, 43, 47, 55, 59, 63, 71, 75, 79, 87, 91, 95, 103, 107, 111, 119, 123, 127, 143, 157, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second13
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second14
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second18
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second14 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14, 14]) [14, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 14]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second15 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14, 15]) [15, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second17 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14, 17]) [17, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 17]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second22 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14, 22]) [22, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second23 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14, 23]) [23, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second26 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14, 26]) [26, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second27 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14, 27]) [27, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second28 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14, 28]) [28, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second29 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14, 29]) [29, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second30 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14, 30]) [30, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second31 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14, 31]) [31, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second39 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14, 39]) [39, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second43 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14, 43]) [43, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second47 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14, 47]) [47, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second55 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14, 55]) [55, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second59 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14, 59]) [59, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second63 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14, 63]) [63, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second71 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14, 71]) [71, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second75 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14, 75]) [75, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second79 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14, 79]) [79, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second87 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14, 87]) [87, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second91 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14, 91]) [91, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14, 95]) [95, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second103 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14, 103]) [103, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second107 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14, 107]) [107, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second111 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14, 111]) [111, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14, 119]) [119, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14, 123]) [123, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14, 127]) [127, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14, 143]) [143, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14, 157]) [157, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14, 159]) [159, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14, 175]) [175, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14, 191]) [191, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14, 207]) [207, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14, 223]) [223, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14, 239]) [239, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14, 255]) [255, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14]) [14] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [14] = [14, 15, 17, 22, 23, 26, 27, 28, 29, 30, 31, 39, 43, 47, 55, 59, 63, 71, 75, 79, 87, 91, 95, 103, 107, 111, 119, 123, 127, 143, 157, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second14
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second17
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second15 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 15]) [15, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second19 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 19]) [19, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second21 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 21]) [21, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second22 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 22]) [22, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second23 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 23]) [23, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second25 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 25]) [25, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second26 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 26]) [26, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second27 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 27]) [27, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second28 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 28]) [28, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second29 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 29]) [29, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second30 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 30]) [30, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second31 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 31]) [31, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second39 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 39]) [39, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second43 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 43]) [43, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second47 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 47]) [47, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second51 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 51]) [51, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second55 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 55]) [55, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second59 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 59]) [59, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second63 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 63]) [63, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second71 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 71]) [71, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second75 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 75]) [75, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second79 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 79]) [79, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second83 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 83]) [83, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second87 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 87]) [87, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second91 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 91]) [91, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 95]) [95, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second99 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 99]) [99, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 99]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second103 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 103]) [103, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second107 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 107]) [107, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second111 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 111]) [111, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second115 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 115]) [115, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 119]) [119, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 123]) [123, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 127]) [127, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 143]) [143, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 157]) [157, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 159]) [159, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 175]) [175, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 191]) [191, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 207]) [207, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 223]) [223, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 239]) [239, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15, 255]) [255, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15]) [15] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [15] = [15, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 71, 75, 79, 83, 87, 91, 95, 99, 103, 107, 111, 115, 119, 123, 127, 143, 157, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second99
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second17 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [17, 17]) [17, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 17]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second19 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [17, 19]) [19, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second21 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [17, 21]) [21, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second23 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [17, 23]) [23, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second25 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [17, 25]) [25, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second27 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [17, 27]) [27, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second29 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [17, 29]) [29, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second31 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [17, 31]) [31, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second51 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [17, 51]) [51, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second55 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [17, 55]) [55, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second59 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [17, 59]) [59, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second63 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [17, 63]) [63, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second83 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [17, 83]) [83, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second87 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [17, 87]) [87, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second91 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [17, 91]) [91, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [17, 95]) [95, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second115 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [17, 115]) [115, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [17, 119]) [119, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [17, 123]) [123, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [17, 127]) [127, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [17, 157]) [157, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [17, 159]) [159, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [17, 191]) [191, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [17, 223]) [223, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [17, 255]) [255, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [17]) [17] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [17] = [17, 19, 21, 23, 25, 27, 29, 31, 51, 55, 59, 63, 83, 87, 91, 95, 115, 119, 123, 127, 157, 159, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second17
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second18 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [18, 18]) [18, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 18]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second19 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [18, 19]) [19, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second22 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [18, 22]) [22, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second23 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [18, 23]) [23, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second26 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [18, 26]) [26, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second27 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [18, 27]) [27, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second30 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [18, 30]) [30, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second31 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [18, 31]) [31, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second51 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [18, 51]) [51, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second55 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [18, 55]) [55, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second59 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [18, 59]) [59, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second63 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [18, 63]) [63, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second83 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [18, 83]) [83, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second87 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [18, 87]) [87, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second91 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [18, 91]) [91, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [18, 95]) [95, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second115 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [18, 115]) [115, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [18, 119]) [119, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [18, 123]) [123, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [18, 127]) [127, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [18, 159]) [159, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [18, 191]) [191, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [18, 223]) [223, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [18, 255]) [255, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [18]) [18] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [18] = [18, 19, 22, 23, 26, 27, 30, 31, 51, 55, 59, 63, 83, 87, 91, 95, 115, 119, 123, 127, 159, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second18
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second19 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 19]) [19, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second21 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 21]) [21, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second22 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 22]) [22, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second23 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 23]) [23, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second25 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 25]) [25, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second26 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 26]) [26, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second27 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 27]) [27, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second29 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 29]) [29, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second30 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 30]) [30, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second31 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 31]) [31, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second39 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 39]) [39, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second43 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 43]) [43, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second47 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 47]) [47, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second51 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 51]) [51, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second55 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 55]) [55, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second59 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 59]) [59, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second63 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 63]) [63, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second71 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 71]) [71, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second75 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 75]) [75, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second79 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 79]) [79, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second83 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 83]) [83, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second87 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 87]) [87, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second91 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 91]) [91, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 95]) [95, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second99 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 99]) [99, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 99]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second103 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 103]) [103, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second107 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 107]) [107, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second111 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 111]) [111, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second115 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 115]) [115, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 119]) [119, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 123]) [123, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 127]) [127, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 143]) [143, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 157]) [157, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 159]) [159, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 175]) [175, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 191]) [191, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 207]) [207, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 223]) [223, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 239]) [239, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19, 255]) [255, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19]) [19] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [19] = [19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 71, 75, 79, 83, 87, 91, 95, 99, 103, 107, 111, 115, 119, 123, 127, 143, 157, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second99
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second20 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [20, 20]) [20, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 20]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second21 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [20, 21]) [21, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second22 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [20, 22]) [22, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second23 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [20, 23]) [23, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second28 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [20, 28]) [28, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second29 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [20, 29]) [29, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second30 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [20, 30]) [30, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second31 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [20, 31]) [31, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second43 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [20, 43]) [43, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second55 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [20, 55]) [55, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second63 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [20, 63]) [63, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second75 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [20, 75]) [75, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second87 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [20, 87]) [87, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [20, 95]) [95, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second99 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [20, 99]) [99, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 99]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second107 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [20, 107]) [107, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [20, 119]) [119, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [20, 127]) [127, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [20, 157]) [157, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [20, 159]) [159, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [20, 191]) [191, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [20, 223]) [223, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [20, 255]) [255, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [20]) [20] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [20] = [20, 21, 22, 23, 28, 29, 30, 31, 43, 55, 63, 75, 87, 95, 99, 107, 119, 127, 157, 159, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second20
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second99
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second21 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [21, 21]) [21, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second22 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [21, 22]) [22, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second23 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [21, 23]) [23, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second25 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [21, 25]) [25, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second27 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [21, 27]) [27, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second28 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [21, 28]) [28, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second29 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [21, 29]) [29, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second30 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [21, 30]) [30, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second31 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [21, 31]) [31, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second39 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [21, 39]) [39, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second47 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [21, 47]) [47, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second51 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [21, 51]) [51, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second55 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [21, 55]) [55, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second59 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [21, 59]) [59, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second63 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [21, 63]) [63, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second71 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [21, 71]) [71, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second79 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [21, 79]) [79, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second83 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [21, 83]) [83, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second87 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [21, 87]) [87, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second91 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [21, 91]) [91, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [21, 95]) [95, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second103 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [21, 103]) [103, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second111 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [21, 111]) [111, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second115 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [21, 115]) [115, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [21, 119]) [119, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [21, 123]) [123, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [21, 127]) [127, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [21, 143]) [143, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [21, 157]) [157, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [21, 159]) [159, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [21, 175]) [175, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [21, 191]) [191, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [21, 207]) [207, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [21, 223]) [223, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [21, 239]) [239, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [21, 255]) [255, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [21]) [21] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [21] = [21, 22, 23, 25, 27, 28, 29, 30, 31, 39, 47, 51, 55, 59, 63, 71, 79, 83, 87, 91, 95, 103, 111, 115, 119, 123, 127, 143, 157, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second22 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [22, 22]) [22, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second23 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [22, 23]) [23, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second26 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [22, 26]) [26, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second27 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [22, 27]) [27, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second28 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [22, 28]) [28, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second29 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [22, 29]) [29, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second30 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [22, 30]) [30, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second31 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [22, 31]) [31, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second39 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [22, 39]) [39, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second47 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [22, 47]) [47, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second51 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [22, 51]) [51, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second55 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [22, 55]) [55, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second59 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [22, 59]) [59, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second63 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [22, 63]) [63, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second71 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [22, 71]) [71, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second79 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [22, 79]) [79, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second83 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [22, 83]) [83, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second87 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [22, 87]) [87, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second91 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [22, 91]) [91, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [22, 95]) [95, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second103 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [22, 103]) [103, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second111 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [22, 111]) [111, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second115 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [22, 115]) [115, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [22, 119]) [119, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [22, 123]) [123, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [22, 127]) [127, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [22, 143]) [143, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [22, 157]) [157, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [22, 159]) [159, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [22, 175]) [175, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [22, 191]) [191, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [22, 207]) [207, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [22, 223]) [223, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [22, 239]) [239, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [22, 255]) [255, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [22]) [22] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [22] = [22, 23, 26, 27, 28, 29, 30, 31, 39, 47, 51, 55, 59, 63, 71, 79, 83, 87, 91, 95, 103, 111, 115, 119, 123, 127, 143, 157, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second23 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23, 23]) [23, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second25 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23, 25]) [25, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second26 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23, 26]) [26, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second27 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23, 27]) [27, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second28 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23, 28]) [28, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second29 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23, 29]) [29, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second30 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23, 30]) [30, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second31 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23, 31]) [31, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second39 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23, 39]) [39, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second43 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23, 43]) [43, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second47 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23, 47]) [47, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second51 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23, 51]) [51, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second55 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23, 55]) [55, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second59 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23, 59]) [59, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second63 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23, 63]) [63, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second71 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23, 71]) [71, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second75 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23, 75]) [75, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second79 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23, 79]) [79, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second83 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23, 83]) [83, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second87 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23, 87]) [87, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second91 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23, 91]) [91, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23, 95]) [95, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second99 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23, 99]) [99, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 99]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second103 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23, 103]) [103, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second107 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23, 107]) [107, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second111 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23, 111]) [111, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second115 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23, 115]) [115, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23, 119]) [119, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23, 123]) [123, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23, 127]) [127, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23, 143]) [143, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23, 157]) [157, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23, 159]) [159, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23, 175]) [175, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23, 191]) [191, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23, 207]) [207, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23, 223]) [223, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23, 239]) [239, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23, 255]) [255, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23]) [23] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [23] = [23, 25, 26, 27, 28, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 71, 75, 79, 83, 87, 91, 95, 99, 103, 107, 111, 115, 119, 123, 127, 143, 157, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second99
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second24 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [24, 24]) [24, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 24]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second25 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [24, 25]) [25, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second26 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [24, 26]) [26, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second27 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [24, 27]) [27, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second28 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [24, 28]) [28, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second29 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [24, 29]) [29, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second30 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [24, 30]) [30, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second31 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [24, 31]) [31, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second39 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [24, 39]) [39, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second59 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [24, 59]) [59, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second63 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [24, 63]) [63, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second71 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [24, 71]) [71, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second91 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [24, 91]) [91, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [24, 95]) [95, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second99 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [24, 99]) [99, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 99]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second103 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [24, 103]) [103, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [24, 123]) [123, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [24, 127]) [127, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [24, 157]) [157, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [24, 159]) [159, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [24, 191]) [191, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [24, 223]) [223, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [24, 255]) [255, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [24]) [24] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [24] = [24, 25, 26, 27, 28, 29, 30, 31, 39, 59, 63, 71, 91, 95, 99, 103, 123, 127, 157, 159, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second24
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second99
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second25 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [25, 25]) [25, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second26 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [25, 26]) [26, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second27 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [25, 27]) [27, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second28 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [25, 28]) [28, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second29 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [25, 29]) [29, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second30 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [25, 30]) [30, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second31 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [25, 31]) [31, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second43 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [25, 43]) [43, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second47 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [25, 47]) [47, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second51 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [25, 51]) [51, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second55 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [25, 55]) [55, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second59 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [25, 59]) [59, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second63 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [25, 63]) [63, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second75 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [25, 75]) [75, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second79 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [25, 79]) [79, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second83 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [25, 83]) [83, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second87 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [25, 87]) [87, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second91 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [25, 91]) [91, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [25, 95]) [95, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second107 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [25, 107]) [107, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second111 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [25, 111]) [111, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second115 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [25, 115]) [115, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [25, 119]) [119, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [25, 123]) [123, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [25, 127]) [127, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [25, 143]) [143, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [25, 157]) [157, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [25, 159]) [159, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [25, 175]) [175, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [25, 191]) [191, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [25, 207]) [207, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [25, 223]) [223, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [25, 239]) [239, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [25, 255]) [255, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [25]) [25] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [25] = [25, 26, 27, 28, 29, 30, 31, 43, 47, 51, 55, 59, 63, 75, 79, 83, 87, 91, 95, 107, 111, 115, 119, 123, 127, 143, 157, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second26 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [26, 26]) [26, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second27 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [26, 27]) [27, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second28 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [26, 28]) [28, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second29 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [26, 29]) [29, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second30 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [26, 30]) [30, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second31 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [26, 31]) [31, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second43 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [26, 43]) [43, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second47 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [26, 47]) [47, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second51 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [26, 51]) [51, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second55 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [26, 55]) [55, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second59 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [26, 59]) [59, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second63 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [26, 63]) [63, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second75 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [26, 75]) [75, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second79 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [26, 79]) [79, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second83 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [26, 83]) [83, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second87 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [26, 87]) [87, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second91 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [26, 91]) [91, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [26, 95]) [95, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second107 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [26, 107]) [107, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second111 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [26, 111]) [111, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second115 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [26, 115]) [115, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [26, 119]) [119, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [26, 123]) [123, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [26, 127]) [127, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [26, 143]) [143, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [26, 157]) [157, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [26, 159]) [159, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [26, 175]) [175, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [26, 191]) [191, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [26, 207]) [207, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [26, 223]) [223, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [26, 239]) [239, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [26, 255]) [255, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [26]) [26] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [26] = [26, 27, 28, 29, 30, 31, 43, 47, 51, 55, 59, 63, 75, 79, 83, 87, 91, 95, 107, 111, 115, 119, 123, 127, 143, 157, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second27 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [27, 27]) [27, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second28 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [27, 28]) [28, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second29 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [27, 29]) [29, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second30 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [27, 30]) [30, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second31 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [27, 31]) [31, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second39 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [27, 39]) [39, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second43 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [27, 43]) [43, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second47 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [27, 47]) [47, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second51 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [27, 51]) [51, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second55 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [27, 55]) [55, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second59 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [27, 59]) [59, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second63 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [27, 63]) [63, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second71 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [27, 71]) [71, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second75 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [27, 75]) [75, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second79 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [27, 79]) [79, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second83 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [27, 83]) [83, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second87 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [27, 87]) [87, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second91 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [27, 91]) [91, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [27, 95]) [95, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second99 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [27, 99]) [99, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 99]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second103 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [27, 103]) [103, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second107 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [27, 107]) [107, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second111 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [27, 111]) [111, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second115 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [27, 115]) [115, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [27, 119]) [119, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [27, 123]) [123, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [27, 127]) [127, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [27, 143]) [143, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [27, 157]) [157, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [27, 159]) [159, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [27, 175]) [175, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [27, 191]) [191, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [27, 207]) [207, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [27, 223]) [223, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [27, 239]) [239, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [27, 255]) [255, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [27]) [27] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [27] = [27, 28, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 71, 75, 79, 83, 87, 91, 95, 99, 103, 107, 111, 115, 119, 123, 127, 143, 157, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second99
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second28 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [28, 28]) [28, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second29 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [28, 29]) [29, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second30 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [28, 30]) [30, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second31 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [28, 31]) [31, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second47 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [28, 47]) [47, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second55 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [28, 55]) [55, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second59 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [28, 59]) [59, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second63 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [28, 63]) [63, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second79 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [28, 79]) [79, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second87 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [28, 87]) [87, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second91 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [28, 91]) [91, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [28, 95]) [95, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second99 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [28, 99]) [99, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 99]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second111 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [28, 111]) [111, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [28, 119]) [119, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [28, 123]) [123, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [28, 127]) [127, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [28, 143]) [143, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [28, 157]) [157, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [28, 159]) [159, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [28, 175]) [175, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [28, 191]) [191, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [28, 207]) [207, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [28, 223]) [223, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [28, 239]) [239, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [28, 255]) [255, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [28]) [28] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [28] = [28, 29, 30, 31, 47, 55, 59, 63, 79, 87, 91, 95, 99, 111, 119, 123, 127, 143, 157, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second99
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second29 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [29, 29]) [29, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second30 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [29, 30]) [30, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second31 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [29, 31]) [31, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second39 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [29, 39]) [39, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second43 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [29, 43]) [43, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second47 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [29, 47]) [47, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second51 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [29, 51]) [51, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second55 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [29, 55]) [55, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second59 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [29, 59]) [59, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second63 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [29, 63]) [63, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second71 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [29, 71]) [71, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second75 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [29, 75]) [75, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second79 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [29, 79]) [79, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second83 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [29, 83]) [83, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second87 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [29, 87]) [87, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second91 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [29, 91]) [91, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [29, 95]) [95, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second103 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [29, 103]) [103, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second107 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [29, 107]) [107, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second111 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [29, 111]) [111, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second115 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [29, 115]) [115, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [29, 119]) [119, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [29, 123]) [123, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [29, 127]) [127, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [29, 143]) [143, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [29, 157]) [157, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [29, 159]) [159, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [29, 175]) [175, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [29, 191]) [191, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [29, 207]) [207, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [29, 223]) [223, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [29, 239]) [239, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [29, 255]) [255, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [29]) [29] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [29] = [29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 71, 75, 79, 83, 87, 91, 95, 103, 107, 111, 115, 119, 123, 127, 143, 157, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second30 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [30, 30]) [30, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second31 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [30, 31]) [31, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second39 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [30, 39]) [39, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second43 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [30, 43]) [43, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second47 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [30, 47]) [47, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second51 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [30, 51]) [51, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second55 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [30, 55]) [55, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second59 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [30, 59]) [59, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second63 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [30, 63]) [63, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second71 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [30, 71]) [71, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second75 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [30, 75]) [75, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second79 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [30, 79]) [79, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second83 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [30, 83]) [83, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second87 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [30, 87]) [87, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second91 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [30, 91]) [91, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [30, 95]) [95, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second103 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [30, 103]) [103, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second107 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [30, 107]) [107, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second111 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [30, 111]) [111, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second115 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [30, 115]) [115, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [30, 119]) [119, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [30, 123]) [123, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [30, 127]) [127, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [30, 143]) [143, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [30, 157]) [157, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [30, 159]) [159, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [30, 175]) [175, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [30, 191]) [191, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [30, 207]) [207, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [30, 223]) [223, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [30, 239]) [239, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [30, 255]) [255, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [30]) [30] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [30] = [30, 31, 39, 43, 47, 51, 55, 59, 63, 71, 75, 79, 83, 87, 91, 95, 103, 107, 111, 115, 119, 123, 127, 143, 157, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second31 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [31, 31]) [31, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second39 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [31, 39]) [39, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second43 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [31, 43]) [43, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second47 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [31, 47]) [47, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second51 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [31, 51]) [51, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second55 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [31, 55]) [55, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second59 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [31, 59]) [59, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second63 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [31, 63]) [63, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second71 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [31, 71]) [71, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second75 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [31, 75]) [75, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second79 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [31, 79]) [79, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second83 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [31, 83]) [83, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second87 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [31, 87]) [87, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second91 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [31, 91]) [91, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [31, 95]) [95, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second99 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [31, 99]) [99, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 99]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second103 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [31, 103]) [103, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second107 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [31, 107]) [107, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second111 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [31, 111]) [111, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second115 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [31, 115]) [115, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [31, 119]) [119, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [31, 123]) [123, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [31, 127]) [127, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [31, 143]) [143, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [31, 157]) [157, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [31, 159]) [159, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [31, 175]) [175, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [31, 191]) [191, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [31, 207]) [207, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [31, 223]) [223, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [31, 239]) [239, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [31, 255]) [255, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [31]) [31] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [31] = [31, 39, 43, 47, 51, 55, 59, 63, 71, 75, 79, 83, 87, 91, 95, 99, 103, 107, 111, 115, 119, 123, 127, 143, 157, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second99
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second39 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [39, 39]) [39, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second47 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [39, 47]) [47, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second55 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [39, 55]) [55, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second63 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [39, 63]) [63, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second71 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [39, 71]) [71, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second75 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [39, 75]) [75, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second79 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [39, 79]) [79, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second83 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [39, 83]) [83, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second87 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [39, 87]) [87, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second91 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [39, 91]) [91, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [39, 95]) [95, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second103 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [39, 103]) [103, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second111 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [39, 111]) [111, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [39, 119]) [119, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [39, 127]) [127, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [39, 143]) [143, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [39, 157]) [157, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [39, 159]) [159, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [39, 175]) [175, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [39, 191]) [191, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [39, 207]) [207, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [39, 223]) [223, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [39, 239]) [239, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [39, 255]) [255, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [39]) [39] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [39] = [39, 47, 55, 63, 71, 75, 79, 83, 87, 91, 95, 103, 111, 119, 127, 143, 157, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second43 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [43, 43]) [43, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second47 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [43, 47]) [47, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second59 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [43, 59]) [59, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second63 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [43, 63]) [63, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second71 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [43, 71]) [71, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second75 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [43, 75]) [75, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second79 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [43, 79]) [79, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second83 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [43, 83]) [83, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second87 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [43, 87]) [87, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second91 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [43, 91]) [91, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [43, 95]) [95, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second107 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [43, 107]) [107, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second111 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [43, 111]) [111, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [43, 123]) [123, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [43, 127]) [127, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [43, 143]) [143, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [43, 157]) [157, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [43, 159]) [159, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [43, 175]) [175, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [43, 191]) [191, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [43, 207]) [207, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [43, 223]) [223, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [43, 239]) [239, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [43, 255]) [255, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [43]) [43] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [43] = [43, 47, 59, 63, 71, 75, 79, 83, 87, 91, 95, 107, 111, 123, 127, 143, 157, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second47 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [47, 47]) [47, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second55 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [47, 55]) [55, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second59 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [47, 59]) [59, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second63 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [47, 63]) [63, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second71 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [47, 71]) [71, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second75 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [47, 75]) [75, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second79 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [47, 79]) [79, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second83 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [47, 83]) [83, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second87 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [47, 87]) [87, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second91 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [47, 91]) [91, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [47, 95]) [95, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second103 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [47, 103]) [103, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second107 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [47, 107]) [107, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second111 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [47, 111]) [111, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [47, 119]) [119, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [47, 123]) [123, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [47, 127]) [127, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [47, 143]) [143, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [47, 157]) [157, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [47, 159]) [159, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [47, 175]) [175, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [47, 191]) [191, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [47, 207]) [207, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [47, 223]) [223, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [47, 239]) [239, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [47, 255]) [255, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [47]) [47] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [47] = [47, 55, 59, 63, 71, 75, 79, 83, 87, 91, 95, 103, 107, 111, 119, 123, 127, 143, 157, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second51 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [51, 51]) [51, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second55 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [51, 55]) [55, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second59 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [51, 59]) [59, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second63 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [51, 63]) [63, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second71 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [51, 71]) [71, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second75 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [51, 75]) [75, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second79 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [51, 79]) [79, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second83 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [51, 83]) [83, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second87 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [51, 87]) [87, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second91 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [51, 91]) [91, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [51, 95]) [95, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second115 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [51, 115]) [115, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [51, 119]) [119, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [51, 123]) [123, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [51, 127]) [127, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [51, 143]) [143, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [51, 157]) [157, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [51, 159]) [159, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [51, 191]) [191, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [51, 207]) [207, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [51, 223]) [223, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [51, 255]) [255, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [51]) [51] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [51] = [51, 55, 59, 63, 71, 75, 79, 83, 87, 91, 95, 115, 119, 123, 127, 143, 157, 159, 191, 207, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second55 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [55, 55]) [55, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second59 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [55, 59]) [59, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second63 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [55, 63]) [63, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second71 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [55, 71]) [71, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second75 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [55, 75]) [75, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second79 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [55, 79]) [79, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second83 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [55, 83]) [83, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second87 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [55, 87]) [87, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second91 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [55, 91]) [91, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [55, 95]) [95, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second103 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [55, 103]) [103, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second111 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [55, 111]) [111, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second115 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [55, 115]) [115, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [55, 119]) [119, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [55, 123]) [123, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [55, 127]) [127, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [55, 143]) [143, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [55, 157]) [157, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [55, 159]) [159, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [55, 175]) [175, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [55, 191]) [191, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [55, 207]) [207, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [55, 223]) [223, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [55, 239]) [239, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [55, 255]) [255, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [55]) [55] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [55] = [55, 59, 63, 71, 75, 79, 83, 87, 91, 95, 103, 111, 115, 119, 123, 127, 143, 157, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second59 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [59, 59]) [59, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second63 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [59, 63]) [63, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second71 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [59, 71]) [71, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second75 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [59, 75]) [75, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second79 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [59, 79]) [79, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second83 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [59, 83]) [83, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second87 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [59, 87]) [87, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second91 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [59, 91]) [91, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [59, 95]) [95, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second107 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [59, 107]) [107, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second111 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [59, 111]) [111, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second115 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [59, 115]) [115, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [59, 119]) [119, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [59, 123]) [123, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [59, 127]) [127, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [59, 143]) [143, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [59, 157]) [157, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [59, 159]) [159, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [59, 175]) [175, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [59, 191]) [191, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [59, 207]) [207, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [59, 223]) [223, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [59, 239]) [239, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [59, 255]) [255, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [59]) [59] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [59] = [59, 63, 71, 75, 79, 83, 87, 91, 95, 107, 111, 115, 119, 123, 127, 143, 157, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second63 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [63, 63]) [63, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second71 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [63, 71]) [71, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second75 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [63, 75]) [75, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second79 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [63, 79]) [79, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second83 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [63, 83]) [83, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second87 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [63, 87]) [87, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second91 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [63, 91]) [91, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [63, 95]) [95, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second103 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [63, 103]) [103, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second107 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [63, 107]) [107, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second111 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [63, 111]) [111, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second115 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [63, 115]) [115, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [63, 119]) [119, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [63, 123]) [123, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [63, 127]) [127, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [63, 143]) [143, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [63, 157]) [157, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [63, 159]) [159, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [63, 175]) [175, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [63, 191]) [191, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [63, 207]) [207, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [63, 223]) [223, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [63, 239]) [239, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [63, 255]) [255, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [63]) [63] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [63] = [63, 71, 75, 79, 83, 87, 91, 95, 103, 107, 111, 115, 119, 123, 127, 143, 157, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First71Second71 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [71, 71]) [71, 71] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [71, 71]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First71Second79 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [71, 79]) [79, 71] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [71, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First71Second87 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [71, 87]) [87, 71] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [71, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First71Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [71, 95]) [95, 71] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [71, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First71Second103 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [71, 103]) [103, 71] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [71, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First71Second111 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [71, 111]) [111, 71] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [71, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First71Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [71, 119]) [119, 71] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [71, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First71Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [71, 127]) [127, 71] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [71, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First71Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [71, 143]) [143, 71] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [71, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First71Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [71, 157]) [157, 71] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [71, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First71Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [71, 159]) [159, 71] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [71, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First71Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [71, 175]) [175, 71] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [71, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First71Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [71, 191]) [191, 71] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [71, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First71Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [71, 207]) [207, 71] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [71, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First71Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [71, 223]) [223, 71] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [71, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First71Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [71, 239]) [239, 71] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [71, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First71Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [71, 255]) [255, 71] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [71, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First71Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [71]) [71] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [71] = [71, 79, 87, 95, 103, 111, 119, 127, 143, 157, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First71Second71
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First71Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First71Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First71Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First71Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First71Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First71Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First71Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First71Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First71Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First71Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First71Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First71Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First71Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First71Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First71Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First71Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First71Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First75Second75 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [75, 75]) [75, 75] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [75, 75]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First75Second79 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [75, 79]) [79, 75] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [75, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First75Second91 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [75, 91]) [91, 75] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [75, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First75Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [75, 95]) [95, 75] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [75, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First75Second107 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [75, 107]) [107, 75] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [75, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First75Second111 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [75, 111]) [111, 75] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [75, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First75Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [75, 123]) [123, 75] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [75, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First75Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [75, 127]) [127, 75] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [75, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First75Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [75, 143]) [143, 75] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [75, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First75Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [75, 157]) [157, 75] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [75, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First75Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [75, 159]) [159, 75] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [75, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First75Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [75, 175]) [175, 75] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [75, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First75Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [75, 191]) [191, 75] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [75, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First75Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [75, 207]) [207, 75] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [75, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First75Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [75, 223]) [223, 75] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [75, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First75Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [75, 239]) [239, 75] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [75, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First75Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [75, 255]) [255, 75] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [75, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First75Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [75]) [75] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [75] = [75, 79, 91, 95, 107, 111, 123, 127, 143, 157, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First75Second75
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First75Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First75Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First75Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First75Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First75Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First75Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First75Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First75Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First75Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First75Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First75Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First75Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First75Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First75Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First75Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First75Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First75Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Second79 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [79, 79]) [79, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Second87 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [79, 87]) [87, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Second91 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [79, 91]) [91, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [79, 95]) [95, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Second103 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [79, 103]) [103, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Second107 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [79, 107]) [107, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Second111 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [79, 111]) [111, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [79, 119]) [119, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [79, 123]) [123, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [79, 127]) [127, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [79, 143]) [143, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [79, 157]) [157, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [79, 159]) [159, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [79, 175]) [175, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [79, 191]) [191, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [79, 207]) [207, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [79, 223]) [223, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [79, 239]) [239, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [79, 255]) [255, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [79]) [79] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [79] = [79, 87, 91, 95, 103, 107, 111, 119, 123, 127, 143, 157, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First83Second83 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [83, 83]) [83, 83] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [83, 83]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First83Second87 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [83, 87]) [87, 83] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [83, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First83Second91 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [83, 91]) [91, 83] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [83, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First83Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [83, 95]) [95, 83] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [83, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First83Second115 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [83, 115]) [115, 83] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [83, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First83Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [83, 119]) [119, 83] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [83, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First83Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [83, 123]) [123, 83] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [83, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First83Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [83, 127]) [127, 83] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [83, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First83Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [83, 143]) [143, 83] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [83, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First83Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [83, 157]) [157, 83] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [83, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First83Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [83, 159]) [159, 83] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [83, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First83Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [83, 175]) [175, 83] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [83, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First83Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [83, 191]) [191, 83] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [83, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First83Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [83, 223]) [223, 83] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [83, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First83Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [83, 255]) [255, 83] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [83, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First83Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [83]) [83] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [83] = [83, 87, 91, 95, 115, 119, 123, 127, 143, 157, 159, 175, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First83Second83
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First83Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First83Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First83Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First83Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First83Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First83Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First83Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First83Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First83Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First83Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First83Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First83Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First83Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First83Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First83Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First87Second87 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [87, 87]) [87, 87] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [87, 87]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First87Second91 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [87, 91]) [91, 87] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [87, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First87Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [87, 95]) [95, 87] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [87, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First87Second103 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [87, 103]) [103, 87] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [87, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First87Second111 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [87, 111]) [111, 87] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [87, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First87Second115 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [87, 115]) [115, 87] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [87, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First87Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [87, 119]) [119, 87] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [87, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First87Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [87, 123]) [123, 87] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [87, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First87Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [87, 127]) [127, 87] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [87, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First87Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [87, 143]) [143, 87] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [87, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First87Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [87, 157]) [157, 87] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [87, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First87Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [87, 159]) [159, 87] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [87, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First87Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [87, 175]) [175, 87] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [87, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First87Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [87, 191]) [191, 87] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [87, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First87Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [87, 207]) [207, 87] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [87, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First87Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [87, 223]) [223, 87] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [87, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First87Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [87, 239]) [239, 87] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [87, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First87Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [87, 255]) [255, 87] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [87, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First87Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [87]) [87] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [87] = [87, 91, 95, 103, 111, 115, 119, 123, 127, 143, 157, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First87Second87
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First87Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First87Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First87Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First87Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First87Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First87Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First87Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First87Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First87Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First87Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First87Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First87Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First87Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First87Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First87Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First87Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First87Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First87Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First91Second91 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [91, 91]) [91, 91] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [91, 91]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First91Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [91, 95]) [95, 91] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [91, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First91Second107 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [91, 107]) [107, 91] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [91, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First91Second111 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [91, 111]) [111, 91] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [91, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First91Second115 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [91, 115]) [115, 91] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [91, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First91Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [91, 119]) [119, 91] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [91, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First91Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [91, 123]) [123, 91] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [91, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First91Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [91, 127]) [127, 91] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [91, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First91Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [91, 143]) [143, 91] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [91, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First91Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [91, 157]) [157, 91] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [91, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First91Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [91, 159]) [159, 91] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [91, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First91Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [91, 175]) [175, 91] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [91, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First91Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [91, 191]) [191, 91] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [91, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First91Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [91, 207]) [207, 91] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [91, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First91Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [91, 223]) [223, 91] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [91, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First91Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [91, 239]) [239, 91] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [91, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First91Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [91, 255]) [255, 91] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [91, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First91Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [91]) [91] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [91] = [91, 95, 107, 111, 115, 119, 123, 127, 143, 157, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First91Second91
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First91Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First91Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First91Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First91Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First91Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First91Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First91Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First91Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First91Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First91Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First91Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First91Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First91Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First91Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First91Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First91Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First91Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First95Second95 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [95, 95]) [95, 95] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First95Second103 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [95, 103]) [103, 95] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First95Second107 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [95, 107]) [107, 95] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First95Second111 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [95, 111]) [111, 95] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First95Second115 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [95, 115]) [115, 95] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First95Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [95, 119]) [119, 95] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First95Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [95, 123]) [123, 95] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First95Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [95, 127]) [127, 95] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First95Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [95, 143]) [143, 95] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First95Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [95, 157]) [157, 95] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First95Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [95, 159]) [159, 95] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First95Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [95, 175]) [175, 95] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First95Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [95, 191]) [191, 95] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First95Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [95, 207]) [207, 95] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First95Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [95, 223]) [223, 95] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First95Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [95, 239]) [239, 95] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First95Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [95, 255]) [255, 95] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First95Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [95]) [95] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [95] = [95, 103, 107, 111, 115, 119, 123, 127, 143, 157, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First95Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First95Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First95Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First95Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First95Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First95Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First95Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First95Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First95Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First95Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First95Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First95Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First95Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First95Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First95Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First95Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First95Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First95Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First99Second99 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [99, 99]) [99, 99] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [99, 99]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First99Second103 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [99, 103]) [103, 99] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [99, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First99Second107 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [99, 107]) [107, 99] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [99, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First99Second111 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [99, 111]) [111, 99] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [99, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First99Second115 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [99, 115]) [115, 99] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [99, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First99Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [99, 119]) [119, 99] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [99, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First99Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [99, 123]) [123, 99] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [99, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First99Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [99, 127]) [127, 99] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [99, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First99Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [99, 143]) [143, 99] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [99, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First99Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [99, 159]) [159, 99] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [99, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First99Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [99, 239]) [239, 99] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [99, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First99Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [99, 255]) [255, 99] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [99, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First99Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [99]) [99] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [99] = [99, 103, 107, 111, 115, 119, 123, 127, 143, 159, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First99Second99
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First99Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First99Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First99Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First99Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First99Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First99Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First99Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First99Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First99Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First99Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First99Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First99Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First103Second103 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [103, 103]) [103, 103] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [103, 103]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First103Second107 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [103, 107]) [107, 103] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [103, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First103Second111 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [103, 111]) [111, 103] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [103, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First103Second115 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [103, 115]) [115, 103] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [103, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First103Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [103, 119]) [119, 103] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [103, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First103Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [103, 123]) [123, 103] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [103, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First103Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [103, 127]) [127, 103] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [103, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First103Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [103, 143]) [143, 103] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [103, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First103Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [103, 157]) [157, 103] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [103, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First103Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [103, 159]) [159, 103] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [103, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First103Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [103, 175]) [175, 103] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [103, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First103Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [103, 191]) [191, 103] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [103, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First103Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [103, 207]) [207, 103] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [103, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First103Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [103, 223]) [223, 103] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [103, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First103Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [103, 239]) [239, 103] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [103, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First103Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [103, 255]) [255, 103] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [103, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First103Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [103]) [103] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [103] = [103, 107, 111, 115, 119, 123, 127, 143, 157, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First103Second103
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First103Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First103Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First103Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First103Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First103Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First103Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First103Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First103Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First103Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First103Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First103Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First103Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First103Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First103Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First103Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First103Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First107Second107 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [107, 107]) [107, 107] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [107, 107]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First107Second111 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [107, 111]) [111, 107] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [107, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First107Second115 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [107, 115]) [115, 107] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [107, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First107Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [107, 119]) [119, 107] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [107, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First107Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [107, 123]) [123, 107] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [107, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First107Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [107, 127]) [127, 107] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [107, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First107Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [107, 143]) [143, 107] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [107, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First107Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [107, 157]) [157, 107] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [107, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First107Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [107, 159]) [159, 107] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [107, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First107Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [107, 175]) [175, 107] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [107, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First107Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [107, 191]) [191, 107] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [107, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First107Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [107, 207]) [207, 107] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [107, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First107Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [107, 223]) [223, 107] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [107, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First107Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [107, 239]) [239, 107] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [107, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First107Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [107, 255]) [255, 107] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [107, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First107Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [107]) [107] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [107] = [107, 111, 115, 119, 123, 127, 143, 157, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First107Second107
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First107Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First107Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First107Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First107Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First107Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First107Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First107Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First107Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First107Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First107Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First107Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First107Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First107Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First107Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First107Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First111Second111 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [111, 111]) [111, 111] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [111, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First111Second115 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [111, 115]) [115, 111] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [111, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First111Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [111, 119]) [119, 111] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [111, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First111Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [111, 123]) [123, 111] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [111, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First111Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [111, 127]) [127, 111] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [111, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First111Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [111, 143]) [143, 111] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [111, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First111Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [111, 157]) [157, 111] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [111, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First111Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [111, 159]) [159, 111] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [111, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First111Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [111, 175]) [175, 111] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [111, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First111Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [111, 191]) [191, 111] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [111, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First111Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [111, 207]) [207, 111] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [111, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First111Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [111, 223]) [223, 111] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [111, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First111Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [111, 239]) [239, 111] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [111, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First111Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [111, 255]) [255, 111] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [111, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First111Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [111]) [111] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [111] = [111, 115, 119, 123, 127, 143, 157, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First111Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First111Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First111Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First111Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First111Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First111Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First111Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First111Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First111Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First111Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First111Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First111Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First111Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First111Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First111Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First115Second115 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [115, 115]) [115, 115] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [115, 115]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First115Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [115, 119]) [119, 115] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [115, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First115Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [115, 123]) [123, 115] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [115, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First115Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [115, 127]) [127, 115] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [115, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First115Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [115, 143]) [143, 115] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [115, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First115Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [115, 157]) [157, 115] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [115, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First115Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [115, 159]) [159, 115] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [115, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First115Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [115, 191]) [191, 115] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [115, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First115Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [115, 223]) [223, 115] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [115, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First115Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [115, 239]) [239, 115] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [115, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First115Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [115, 255]) [255, 115] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [115, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First115Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [115]) [115] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [115] = [115, 119, 123, 127, 143, 157, 159, 191, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First115Second115
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First115Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First115Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First115Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First115Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First115Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First115Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First115Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First115Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First115Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First115Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First115Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First119Second119 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [119, 119]) [119, 119] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [119, 119]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First119Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [119, 123]) [123, 119] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [119, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First119Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [119, 127]) [127, 119] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [119, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First119Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [119, 143]) [143, 119] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [119, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First119Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [119, 157]) [157, 119] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [119, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First119Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [119, 159]) [159, 119] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [119, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First119Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [119, 175]) [175, 119] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [119, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First119Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [119, 191]) [191, 119] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [119, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First119Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [119, 207]) [207, 119] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [119, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First119Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [119, 223]) [223, 119] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [119, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First119Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [119, 239]) [239, 119] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [119, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First119Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [119, 255]) [255, 119] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [119, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First119Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [119]) [119] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [119] = [119, 123, 127, 143, 157, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First119Second119
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First119Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First119Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First119Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First119Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First119Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First119Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First119Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First119Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First119Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First119Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First119Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First119Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First123Second123 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [123, 123]) [123, 123] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [123, 123]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First123Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [123, 127]) [127, 123] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [123, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First123Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [123, 143]) [143, 123] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [123, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First123Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [123, 157]) [157, 123] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [123, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First123Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [123, 159]) [159, 123] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [123, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First123Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [123, 175]) [175, 123] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [123, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First123Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [123, 191]) [191, 123] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [123, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First123Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [123, 207]) [207, 123] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [123, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First123Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [123, 223]) [223, 123] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [123, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First123Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [123, 239]) [239, 123] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [123, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First123Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [123, 255]) [255, 123] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [123, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First123Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [123]) [123] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [123] = [123, 127, 143, 157, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First123Second123
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First123Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First123Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First123Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First123Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First123Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First123Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First123Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First123Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First123Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First123Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First123Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First127Second127 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [127, 127]) [127, 127] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [127, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First127Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [127, 143]) [143, 127] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [127, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First127Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [127, 157]) [157, 127] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [127, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First127Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [127, 159]) [159, 127] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [127, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First127Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [127, 175]) [175, 127] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [127, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First127Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [127, 191]) [191, 127] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [127, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First127Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [127, 207]) [207, 127] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [127, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First127Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [127, 223]) [223, 127] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [127, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First127Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [127, 239]) [239, 127] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [127, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First127Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [127, 255]) [255, 127] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [127, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First127Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [127]) [127] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [127] = [127, 143, 157, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First127Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First127Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First127Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First127Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First127Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First127Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First127Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First127Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First127Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First127Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First127Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First143Second143 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [143, 143]) [143, 143] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [143, 143]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First143Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [143, 159]) [159, 143] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [143, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First143Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [143, 175]) [175, 143] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [143, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First143Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [143, 191]) [191, 143] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [143, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First143Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [143, 207]) [207, 143] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [143, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First143Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [143, 223]) [223, 143] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [143, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First143Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [143, 239]) [239, 143] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [143, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First143Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [143, 255]) [255, 143] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [143, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First143Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [143]) [143] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [143] = [143, 159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First143Second143
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First143Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First143Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First143Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First143Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First143Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First143Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First143Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First143Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First157Second157 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [157, 157]) [157, 157] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [157, 157]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First157Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [157, 159]) [159, 157] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [157, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First157Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [157, 191]) [191, 157] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [157, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First157Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [157, 223]) [223, 157] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [157, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First157Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [157, 255]) [255, 157] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [157, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First157Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [157]) [157] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [157] = [157, 159, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First157Second157
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First157Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First157Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First157Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First157Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First157Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First159Second159 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [159, 159]) [159, 159] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [159, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First159Second175 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [159, 175]) [175, 159] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [159, 175]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First159Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [159, 191]) [191, 159] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [159, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First159Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [159, 207]) [207, 159] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [159, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First159Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [159, 223]) [223, 159] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [159, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First159Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [159, 239]) [239, 159] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [159, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First159Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [159, 255]) [255, 159] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [159, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First159Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [159]) [159] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [159] = [159, 175, 191, 207, 223, 239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First159Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First159Second175
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First159Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First159Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First159Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First159Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First159Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First159Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First175Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [175, 207]) [207, 175] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [175, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First175Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [175, 223]) [223, 175] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [175, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First175Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [175]) [175] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [175] = [207, 223] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First175Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First175Second223

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First175Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First191Second191 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [191, 191]) [191, 191] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [191, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First191Second207 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [191, 207]) [207, 191] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [191, 207]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First191Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [191, 223]) [223, 191] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [191, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First191Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [191, 255]) [255, 191] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [191, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First191Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [191]) [191] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [191] = [191, 207, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First191Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First191Second207
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First191Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First191Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First191Scanned

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First207Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [207]) [207] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [207] = [] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First207Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First223Second223 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [223, 223]) [223, 223] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [223, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First223Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [223, 255]) [255, 223] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [223, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First223Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [223]) [223] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [223] = [223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First223Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First223Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First223Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First239Second239 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [239, 239]) [239, 239] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [239, 239]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First239Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [239, 255]) [255, 239] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [239, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First239Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [239]) [239] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [239] = [239, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First239Second239
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First239Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First239Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First255Second255 : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [255, 255]) [255, 255] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [255, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First255Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [255]) [255] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13After [255] = [255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First255Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First255Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Scanned : scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache 4 FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Options [] FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro first present
  change first ∈ [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 71, 75, 79, 83, 87, 91, 95, 99, 103, 107, 111, 115, 119, 123, 127, 143, 157, 159, 175, 191, 207, 223, 239, 255] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First3Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First5Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First6Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First7Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First9Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First10Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First11Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First12Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First13Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First14Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First15Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First17Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First18Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First19Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First20Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First21Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First22Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First23Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First24Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First25Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First26Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First27Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First28Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First29Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First30Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First31Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First39Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First43Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First47Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First51Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First55Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First59Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First63Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First71Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First75Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First79Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First83Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First87Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First91Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First95Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First99Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First103Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First107Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First111Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First115Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First119Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First123Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First127Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First143Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First157Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First159Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First175Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First191Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First207Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First223Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First239Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13First255Scanned

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Verified
    (witnesses : List RankPrefixWitness) :
    scanFilteredLast (commonCache FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Lower) 4 (upperChoices FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Lower) []
      (fun upper => rankPrefixRejects witnesses upper ||
        prunedMixedLeaf 8 12 (lowDimensionalPairPartitionCheck 2 12)
          lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Prepare upper) FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Lower upper) = true := by
  rw [FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Cache_eq, FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Options_eq]
  refine scanFilteredLast_mono (fun upper accepted => ?_) FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Scanned
  rcases Bool.or_eq_true_iff.mp accepted with archived | accepted
  · exact Bool.or_eq_true_iff.mpr (Or.inr (FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Archive_sound archived))
  unfold FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Check at accepted
  unfold prunedMixedLeaf
  simp only [noPrincipalUpper_eq_list]
  simp only [Bool.or_eq_true_iff] at accepted ⊢
  grind

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_3_13Verified

end FiniteTopology.HighTarget
