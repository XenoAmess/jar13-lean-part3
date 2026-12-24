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

def FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower : Rows := [0, 0, 0, 0, 0, 3, 13, 22]

def FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Options : List Nat := [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 79, 93, 95, 111, 127, 151, 158, 159, 183, 191, 223, 255]

def FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache : Array Bool := #[false, true, true, false, true, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, true, false, true, false, false, false, false, false, false, false, false, false, true, false, true, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, true, true, false, false, false, false, false, false, false, false, false, false, true, true, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, true, true, true, true, false, false, false, false, true, true, true, true, false, false, false, false, true, true, true, true, false, false, false, true, false, true, true, false, false, false, false, true, false, true, true, false, false, false, false, true, false, true, true, false, false, false, false, true, false, true, true, false]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Options_eq : upperChoices FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower = FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Options := by
  decide +kernel

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache_eq : commonCache FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower = FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache := by
  decide +kernel

def FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Following (options : List Nat) (chosen : Nat) : List Nat :=
  options.filter fun later => decide (chosen ≤ later) && compatible FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache chosen later

def FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After (prior : Rows) : List Nat :=
  prior.foldl FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Following FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Options

def FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check (upper : Rows) : Bool :=
  !(twiceCovered 8 (upper.foldl addCoverage (0,0))) ||
    let above := transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ upper)
    !(noPrincipalUpperList 12 above) || lowDimensionalPairPartitionCheck 2 12 above

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache_eq
#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Options_eq

def FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare : Rows → RelabelLower
  | [3, 24, 255, 255] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[0, 1, 2, 3, 4, 5, 6, 7]]⟩
  | [3, 28, 255, 255] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[0, 1, 2, 3, 4, 5, 6, 7]]⟩
  | [5, 24, 255, 255] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[0, 1, 2, 3, 4, 5, 6, 7]]⟩
  | [5, 26, 255, 255] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[0, 1, 2, 3, 4, 5, 6, 7]]⟩
  | [6, 24, 255, 255] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[1, 0, 2, 4, 3, 5, 7, 6]]⟩
  | [6, 25, 255, 255] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[1, 0, 2, 4, 3, 5, 7, 6]]⟩
  | [7, 24, 255, 255] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[0, 1, 2, 3, 4, 5, 6, 7]]⟩
  | [9, 18, 255, 255] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[0, 1, 2, 3, 4, 5, 6, 7]]⟩
  | [9, 20, 255, 255] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[0, 1, 2, 3, 4, 5, 6, 7]]⟩
  | [9, 22, 255, 255] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[0, 1, 2, 3, 4, 5, 6, 7]]⟩
  | [10, 17, 255, 255] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[0, 1, 2, 3, 4, 5, 6, 7]]⟩
  | [10, 20, 255, 255] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[0, 1, 2, 3, 4, 5, 6, 7]]⟩
  | [10, 21, 255, 255] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[0, 1, 2, 3, 4, 5, 6, 7]]⟩
  | [11, 20, 255, 255] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[0, 1, 2, 3, 4, 5, 6, 7]]⟩
  | [12, 17, 255, 255] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[1, 0, 2, 4, 3, 5, 7, 6]]⟩
  | [12, 18, 255, 255] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[1, 0, 2, 4, 3, 5, 7, 6]]⟩
  | [12, 19, 255, 255] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[1, 0, 2, 4, 3, 5, 7, 6]]⟩
  | [12, 51, 255, 255] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[0, 1, 2, 3, 4, 5, 6, 7]]⟩
  | [13, 18, 255, 255] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[1, 0, 2, 4, 3, 5, 7, 6]]⟩
  | [14, 17, 255, 255] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[1, 0, 2, 4, 3, 5, 7, 6]]⟩
  | [20, 43, 255, 255] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[1, 0, 2, 4, 3, 5, 7, 6]]⟩
  | [24, 39, 255, 255] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[0, 1, 2, 3, 4, 5, 6, 7]]⟩
  | [24, 255, 255, 255] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[0, 1, 2, 3, 4, 5, 6, 7]]⟩
  | [25, 255, 255, 255] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[0, 1, 2, 3, 4, 5, 6, 7]]⟩
  | [26, 255, 255, 255] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[1, 0, 2, 4, 3, 5, 7, 6]]⟩
  | [27, 255, 255, 255] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[0, 1, 2, 3, 4, 5, 6, 7]]⟩
  | [28, 255, 255, 255] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[0, 1, 2, 3, 4, 5, 6, 7]]⟩
  | [29, 255, 255, 255] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[0, 1, 2, 3, 4, 5, 6, 7]]⟩
  | [30, 255, 255, 255] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[1, 0, 2, 4, 3, 5, 7, 6]]⟩
  | [31, 255, 255, 255] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[0, 1, 2, 3, 4, 5, 6, 7]]⟩
  | [59, 255, 255, 255] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[0, 1, 2, 3, 4, 5, 6, 7]]⟩
  | [63, 255, 255, 255] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[0, 1, 2, 3, 4, 5, 6, 7]]⟩
  | [25, 111, 183, 223] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[0, 1, 2, 3, 4, 5, 6, 7]]⟩
  | [26, 111, 183, 223] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[1, 0, 2, 4, 3, 5, 7, 6]]⟩
  | [27, 111, 183, 223] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[0, 1, 2, 3, 4, 5, 6, 7]]⟩
  | [28, 111, 183, 223] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[0, 1, 2, 3, 4, 5, 6, 7]]⟩
  | [29, 111, 183, 223] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[0, 1, 2, 3, 4, 5, 6, 7]]⟩
  | [30, 111, 183, 223] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[1, 0, 2, 4, 3, 5, 7, 6]]⟩
  | [31, 111, 183, 223] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[0, 1, 2, 3, 4, 5, 6, 7]]⟩
  | [59, 111, 183, 223] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[0, 1, 2, 3, 4, 5, 6, 7]]⟩
  | [63, 111, 183, 223] => ⟨8, [0, 0, 0, 0, 0, 3, 13, 22], [[0, 1, 2, 3, 4, 5, 6, 7]]⟩
  | _ => ⟨8, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower, [List.range 8]⟩

def FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22ArchiveKeys : List Rows := [[3, 24, 255, 255], [3, 28, 255, 255], [5, 24, 255, 255], [5, 26, 255, 255], [6, 24, 255, 255], [6, 25, 255, 255], [7, 24, 255, 255], [9, 18, 255, 255], [9, 20, 255, 255], [9, 22, 255, 255], [10, 17, 255, 255], [10, 20, 255, 255], [10, 21, 255, 255], [11, 20, 255, 255], [12, 17, 255, 255], [12, 18, 255, 255], [12, 19, 255, 255], [12, 51, 255, 255], [13, 18, 255, 255], [14, 17, 255, 255], [20, 43, 255, 255], [24, 39, 255, 255], [24, 255, 255, 255], [25, 255, 255, 255], [26, 255, 255, 255], [27, 255, 255, 255], [28, 255, 255, 255], [29, 255, 255, 255], [30, 255, 255, 255], [31, 255, 255, 255], [59, 255, 255, 255], [63, 255, 255, 255], [25, 111, 183, 223], [26, 111, 183, 223], [27, 111, 183, 223], [28, 111, 183, 223], [29, 111, 183, 223], [30, 111, 183, 223], [31, 111, 183, 223], [59, 111, 183, 223], [63, 111, 183, 223]]

def FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Archived (upper : Rows) : Bool :=
  FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22ArchiveKeys.any (fun row => upper == row)

def FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck (upper : Rows) : Bool :=
  FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Archived upper || FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check upper

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route0 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [3, 24, 255, 255])
      [3, 24, 255, 255] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [3, 24, 255, 255])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [3, 24, 255, 255]) [3, 24, 255, 255] =
      some ⟨297, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 297 = some [3424, 3488, 3264, 3648, 3712, 3072, 3072, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route1 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [3, 28, 255, 255])
      [3, 28, 255, 255] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [3, 28, 255, 255])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [3, 28, 255, 255]) [3, 28, 255, 255] =
      some ⟨298, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 298 = some [3424, 3488, 3776, 3648, 3712, 3072, 3072, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route2 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [5, 24, 255, 255])
      [5, 24, 255, 255] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [5, 24, 255, 255])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [5, 24, 255, 255]) [5, 24, 255, 255] =
      some ⟨299, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 299 = some [3424, 3232, 3520, 3648, 3712, 3072, 3072, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route3 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [5, 26, 255, 255])
      [5, 26, 255, 255] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [5, 26, 255, 255])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [5, 26, 255, 255]) [5, 26, 255, 255] =
      some ⟨300, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 300 = some [3424, 3744, 3520, 3648, 3712, 3072, 3072, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route4 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [6, 24, 255, 255])
      [6, 24, 255, 255] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [6, 24, 255, 255])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [6, 24, 255, 255]) [6, 24, 255, 255] =
      some ⟨299, #[1, 0, 2, 4, 3, 5, 7, 6, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 299 = some [3424, 3232, 3520, 3648, 3712, 3072, 3072, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route5 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [6, 25, 255, 255])
      [6, 25, 255, 255] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [6, 25, 255, 255])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [6, 25, 255, 255]) [6, 25, 255, 255] =
      some ⟨300, #[1, 0, 2, 4, 3, 5, 7, 6, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 300 = some [3424, 3744, 3520, 3648, 3712, 3072, 3072, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route6 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [7, 24, 255, 255])
      [7, 24, 255, 255] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [7, 24, 255, 255])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [7, 24, 255, 255]) [7, 24, 255, 255] =
      some ⟨301, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 301 = some [3424, 3488, 3520, 3648, 3712, 3072, 3072, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route7 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [9, 18, 255, 255])
      [9, 18, 255, 255] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [9, 18, 255, 255])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [9, 18, 255, 255]) [9, 18, 255, 255] =
      some ⟨302, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 302 = some [3424, 3744, 3264, 3392, 3712, 3072, 3072, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route8 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [9, 20, 255, 255])
      [9, 20, 255, 255] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [9, 20, 255, 255])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [9, 20, 255, 255]) [9, 20, 255, 255] =
      some ⟨303, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 303 = some [3424, 3232, 3776, 3392, 3712, 3072, 3072, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route9 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [9, 22, 255, 255])
      [9, 22, 255, 255] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [9, 22, 255, 255])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [9, 22, 255, 255]) [9, 22, 255, 255] =
      some ⟨304, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 304 = some [3424, 3744, 3776, 3392, 3712, 3072, 3072, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route10 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [10, 17, 255, 255])
      [10, 17, 255, 255] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [10, 17, 255, 255])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [10, 17, 255, 255]) [10, 17, 255, 255] =
      some ⟨305, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 305 = some [3680, 3488, 3264, 3392, 3712, 3072, 3072, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route11 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [10, 20, 255, 255])
      [10, 20, 255, 255] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [10, 20, 255, 255])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [10, 20, 255, 255]) [10, 20, 255, 255] =
      some ⟨306, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 306 = some [3168, 3488, 3776, 3392, 3712, 3072, 3072, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route12 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [10, 21, 255, 255])
      [10, 21, 255, 255] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [10, 21, 255, 255])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [10, 21, 255, 255]) [10, 21, 255, 255] =
      some ⟨307, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 307 = some [3680, 3488, 3776, 3392, 3712, 3072, 3072, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route13 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [11, 20, 255, 255])
      [11, 20, 255, 255] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [11, 20, 255, 255])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [11, 20, 255, 255]) [11, 20, 255, 255] =
      some ⟨308, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 308 = some [3424, 3488, 3776, 3392, 3712, 3072, 3072, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route14 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [12, 17, 255, 255])
      [12, 17, 255, 255] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [12, 17, 255, 255])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [12, 17, 255, 255]) [12, 17, 255, 255] =
      some ⟨306, #[1, 0, 2, 4, 3, 5, 7, 6, 9, 8, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 306 = some [3168, 3488, 3776, 3392, 3712, 3072, 3072, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route15 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [12, 18, 255, 255])
      [12, 18, 255, 255] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [12, 18, 255, 255])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [12, 18, 255, 255]) [12, 18, 255, 255] =
      some ⟨303, #[1, 0, 2, 4, 3, 5, 7, 6, 9, 8, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 303 = some [3424, 3232, 3776, 3392, 3712, 3072, 3072, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route16 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [12, 19, 255, 255])
      [12, 19, 255, 255] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [12, 19, 255, 255])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [12, 19, 255, 255]) [12, 19, 255, 255] =
      some ⟨308, #[1, 0, 2, 4, 3, 5, 7, 6, 9, 8, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 308 = some [3424, 3488, 3776, 3392, 3712, 3072, 3072, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route17 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [12, 51, 255, 255])
      [12, 51, 255, 255] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [12, 51, 255, 255])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [12, 51, 255, 255]) [12, 51, 255, 255] =
      some ⟨309, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 309 = some [3680, 3744, 3520, 3392, 3712, 3584, 3072, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route18 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [13, 18, 255, 255])
      [13, 18, 255, 255] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [13, 18, 255, 255])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [13, 18, 255, 255]) [13, 18, 255, 255] =
      some ⟨304, #[1, 0, 2, 4, 3, 5, 7, 6, 9, 8, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 304 = some [3424, 3744, 3776, 3392, 3712, 3072, 3072, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route19 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [14, 17, 255, 255])
      [14, 17, 255, 255] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [14, 17, 255, 255])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [14, 17, 255, 255]) [14, 17, 255, 255] =
      some ⟨307, #[1, 0, 2, 4, 3, 5, 7, 6, 9, 8, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 307 = some [3680, 3488, 3776, 3392, 3712, 3072, 3072, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route20 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [20, 43, 255, 255])
      [20, 43, 255, 255] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [20, 43, 255, 255])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [20, 43, 255, 255]) [20, 43, 255, 255] =
      some ⟨309, #[1, 0, 2, 4, 3, 5, 7, 6, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 309 = some [3680, 3744, 3520, 3392, 3712, 3584, 3072, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route21 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [24, 39, 255, 255])
      [24, 39, 255, 255] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [24, 39, 255, 255])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [24, 39, 255, 255]) [24, 39, 255, 255] =
      some ⟨310, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 310 = some [3680, 3744, 3776, 3392, 3456, 3584, 3072, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route22 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [24, 255, 255, 255])
      [24, 255, 255, 255] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [24, 255, 255, 255])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [24, 255, 255, 255]) [24, 255, 255, 255] =
      some ⟨311, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 311 = some [3680, 3744, 3776, 3904, 3968, 3584, 3584, 3584, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route23 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [25, 255, 255, 255])
      [25, 255, 255, 255] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [25, 255, 255, 255])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [25, 255, 255, 255]) [25, 255, 255, 255] =
      some ⟨313, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 313 = some [3936, 3744, 3776, 3904, 3968, 3584, 3584, 3584, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route24 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [26, 255, 255, 255])
      [26, 255, 255, 255] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [26, 255, 255, 255])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [26, 255, 255, 255]) [26, 255, 255, 255] =
      some ⟨313, #[1, 0, 2, 4, 3, 5, 7, 6, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 313 = some [3936, 3744, 3776, 3904, 3968, 3584, 3584, 3584, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route25 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [27, 255, 255, 255])
      [27, 255, 255, 255] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [27, 255, 255, 255])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [27, 255, 255, 255]) [27, 255, 255, 255] =
      some ⟨315, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 315 = some [3936, 4000, 3776, 3904, 3968, 3584, 3584, 3584, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route26 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [28, 255, 255, 255])
      [28, 255, 255, 255] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [28, 255, 255, 255])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [28, 255, 255, 255]) [28, 255, 255, 255] =
      some ⟨317, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 317 = some [3680, 3744, 4032, 3904, 3968, 3584, 3584, 3584, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route27 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [29, 255, 255, 255])
      [29, 255, 255, 255] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [29, 255, 255, 255])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [29, 255, 255, 255]) [29, 255, 255, 255] =
      some ⟨319, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 319 = some [3936, 3744, 4032, 3904, 3968, 3584, 3584, 3584, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route28 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [30, 255, 255, 255])
      [30, 255, 255, 255] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [30, 255, 255, 255])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [30, 255, 255, 255]) [30, 255, 255, 255] =
      some ⟨319, #[1, 0, 2, 4, 3, 5, 7, 6, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 319 = some [3936, 3744, 4032, 3904, 3968, 3584, 3584, 3584, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route29 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [31, 255, 255, 255])
      [31, 255, 255, 255] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [31, 255, 255, 255])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [31, 255, 255, 255]) [31, 255, 255, 255] =
      some ⟨321, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 321 = some [3936, 4000, 4032, 3904, 3968, 3584, 3584, 3584, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route30 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [59, 255, 255, 255])
      [59, 255, 255, 255] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [59, 255, 255, 255])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [59, 255, 255, 255]) [59, 255, 255, 255] =
      some ⟨323, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 323 = some [3936, 4000, 3776, 3904, 3968, 3840, 3584, 3584, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route31 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [63, 255, 255, 255])
      [63, 255, 255, 255] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [63, 255, 255, 255])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [63, 255, 255, 255]) [63, 255, 255, 255] =
      some ⟨325, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 325 = some [3936, 4000, 4032, 3904, 3968, 3840, 3584, 3584, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route32 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [25, 111, 183, 223])
      [25, 111, 183, 223] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [25, 111, 183, 223])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [25, 111, 183, 223]) [25, 111, 183, 223] =
      some ⟨312, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 312 = some [3936, 3744, 3776, 2880, 3456, 1536, 2560, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route33 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [26, 111, 183, 223])
      [26, 111, 183, 223] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [26, 111, 183, 223])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [26, 111, 183, 223]) [26, 111, 183, 223] =
      some ⟨312, #[1, 0, 2, 4, 3, 5, 7, 6, 8, 10, 9, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 312 = some [3936, 3744, 3776, 2880, 3456, 1536, 2560, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route34 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [27, 111, 183, 223])
      [27, 111, 183, 223] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [27, 111, 183, 223])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [27, 111, 183, 223]) [27, 111, 183, 223] =
      some ⟨314, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 314 = some [3936, 4000, 3776, 2880, 3456, 1536, 2560, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route35 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [28, 111, 183, 223])
      [28, 111, 183, 223] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [28, 111, 183, 223])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [28, 111, 183, 223]) [28, 111, 183, 223] =
      some ⟨316, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 316 = some [3680, 3744, 4032, 2880, 3456, 1536, 2560, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route36 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [29, 111, 183, 223])
      [29, 111, 183, 223] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [29, 111, 183, 223])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [29, 111, 183, 223]) [29, 111, 183, 223] =
      some ⟨318, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 318 = some [3936, 3744, 4032, 2880, 3456, 1536, 2560, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route37 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [30, 111, 183, 223])
      [30, 111, 183, 223] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [30, 111, 183, 223])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [30, 111, 183, 223]) [30, 111, 183, 223] =
      some ⟨318, #[1, 0, 2, 4, 3, 5, 7, 6, 8, 10, 9, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 318 = some [3936, 3744, 4032, 2880, 3456, 1536, 2560, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route38 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [31, 111, 183, 223])
      [31, 111, 183, 223] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [31, 111, 183, 223])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [31, 111, 183, 223]) [31, 111, 183, 223] =
      some ⟨320, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 320 = some [3936, 4000, 4032, 2880, 3456, 1536, 2560, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route39 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [59, 111, 183, 223])
      [59, 111, 183, 223] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [59, 111, 183, 223])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [59, 111, 183, 223]) [59, 111, 183, 223] =
      some ⟨322, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 322 = some [3936, 4000, 3776, 2880, 3456, 1792, 2560, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route40 :
    matchPrepared 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [63, 111, 183, 223])
      [63, 111, 183, 223] (transposeRows (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower ++ [63, 111, 183, 223])) = true := by
  have found : relabelTransition 12 lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare [63, 111, 183, 223]) [63, 111, 183, 223] =
      some ⟨324, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩ := by rfl
  have target : lowDim534IndexedBank.target? 324 = some [3936, 4000, 4032, 2880, 3456, 1792, 2560, 3072, 0, 0, 0, 0] := by rfl
  simp only [matchPrepared, found, target]
  decide +kernel

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Archive_sound {upper : Rows} (matched : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Archived upper = true) :
    prunedMixedLeaf 8 12 (lowDimensionalPairPartitionCheck 2 12) lowDim534IndexedBank
      (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare upper) FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower upper = true := by
  obtain ⟨candidate, present, equal⟩ := List.any_eq_true.mp matched
  have equation : upper = candidate := beq_iff_eq.mp equal
  subst upper
  simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22ArchiveKeys, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route0, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route1, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route2, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route3, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route4, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route5, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route6, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route7, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route8, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route9, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route10, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route11, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route12, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route13, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route14, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route15, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route16, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route17, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route18, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route19, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route20, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route21, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route22, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route23, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route24, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route25, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route26, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route27, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route28, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route29, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route30, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route31, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route32, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route33, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route34, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route35, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route36, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route37, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route38, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route39, Bool.true_or, Bool.or_true]
  · simp only [prunedMixedLeaf, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Route40, Bool.true_or, Bool.or_true]

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Archive_sound

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second3 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [3, 3]) [3, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 3]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second7 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [3, 7]) [7, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 7]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second11 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [3, 11]) [11, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 11]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second12 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [3, 12]) [12, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 12]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [3, 15]) [15, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second19 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [3, 19]) [19, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second20 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [3, 20]) [20, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 20]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [3, 23]) [23, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second24 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [3, 24]) [24, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 24]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [3, 27]) [27, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [3, 28]) [28, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [3, 31]) [31, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [3, 39]) [39, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [3, 43]) [43, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [3, 47]) [47, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [3, 51]) [51, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [3, 55]) [55, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [3, 59]) [59, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [3, 63]) [63, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [3, 79]) [79, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [3, 95]) [95, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [3, 111]) [111, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [3, 127]) [127, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second151 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [3, 151]) [151, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 151]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [3, 159]) [159, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second183 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [3, 183]) [183, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 183]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [3, 191]) [191, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [3, 223]) [223, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [3, 255]) [255, 3] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [3, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [3]) [3] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [3] = [3, 7, 11, 12, 15, 19, 20, 23, 24, 27, 28, 31, 39, 43, 47, 51, 55, 59, 63, 79, 95, 111, 127, 151, 159, 183, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second3
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second7
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second11
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second12
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second20
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second24
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second151
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second183
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second5 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [5, 5]) [5, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 5]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second7 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [5, 7]) [7, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 7]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second10 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [5, 10]) [10, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 10]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second13 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [5, 13]) [13, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 13]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [5, 15]) [15, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second18 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [5, 18]) [18, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 18]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second21 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [5, 21]) [21, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [5, 23]) [23, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second24 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [5, 24]) [24, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 24]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [5, 26]) [26, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [5, 29]) [29, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [5, 31]) [31, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [5, 39]) [39, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [5, 47]) [47, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [5, 55]) [55, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [5, 63]) [63, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [5, 79]) [79, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second93 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [5, 93]) [93, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 93]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [5, 95]) [95, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [5, 111]) [111, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [5, 127]) [127, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second151 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [5, 151]) [151, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 151]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [5, 159]) [159, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second183 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [5, 183]) [183, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 183]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [5, 191]) [191, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [5, 223]) [223, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [5, 255]) [255, 5] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [5, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [5]) [5] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [5] = [5, 7, 10, 13, 15, 18, 21, 23, 24, 26, 29, 31, 39, 47, 55, 63, 79, 93, 95, 111, 127, 151, 159, 183, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second5
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second7
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second10
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second13
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second18
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second24
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second93
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second151
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second183
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second6 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [6, 6]) [6, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 6]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second7 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [6, 7]) [7, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 7]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second9 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [6, 9]) [9, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 9]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second14 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [6, 14]) [14, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 14]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [6, 15]) [15, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second17 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [6, 17]) [17, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 17]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [6, 22]) [22, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [6, 23]) [23, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second24 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [6, 24]) [24, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 24]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [6, 25]) [25, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [6, 30]) [30, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [6, 31]) [31, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [6, 39]) [39, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [6, 47]) [47, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [6, 55]) [55, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [6, 63]) [63, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [6, 79]) [79, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [6, 95]) [95, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [6, 111]) [111, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [6, 127]) [127, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second151 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [6, 151]) [151, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 151]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second158 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [6, 158]) [158, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 158]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [6, 159]) [159, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second183 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [6, 183]) [183, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 183]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [6, 191]) [191, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [6, 223]) [223, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [6, 255]) [255, 6] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [6, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [6]) [6] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [6] = [6, 7, 9, 14, 15, 17, 22, 23, 24, 25, 30, 31, 39, 47, 55, 63, 79, 95, 111, 127, 151, 158, 159, 183, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second6
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second7
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second9
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second14
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second17
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second24
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second151
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second158
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second183
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second7 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [7, 7]) [7, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 7]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second11 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [7, 11]) [11, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 11]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second13 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [7, 13]) [13, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 13]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second14 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [7, 14]) [14, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 14]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [7, 15]) [15, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second19 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [7, 19]) [19, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second21 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [7, 21]) [21, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [7, 22]) [22, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [7, 23]) [23, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second24 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [7, 24]) [24, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 24]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [7, 27]) [27, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [7, 29]) [29, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [7, 30]) [30, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [7, 31]) [31, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [7, 39]) [39, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [7, 43]) [43, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [7, 47]) [47, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [7, 51]) [51, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [7, 55]) [55, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [7, 59]) [59, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [7, 63]) [63, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [7, 79]) [79, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second93 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [7, 93]) [93, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 93]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [7, 95]) [95, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [7, 111]) [111, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [7, 127]) [127, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second151 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [7, 151]) [151, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 151]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second158 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [7, 158]) [158, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 158]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [7, 159]) [159, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second183 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [7, 183]) [183, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 183]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [7, 191]) [191, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [7, 223]) [223, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [7, 255]) [255, 7] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [7, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [7]) [7] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [7] = [7, 11, 13, 14, 15, 19, 21, 22, 23, 24, 27, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 79, 93, 95, 111, 127, 151, 158, 159, 183, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second7
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second11
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second13
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second14
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second24
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second93
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second151
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second158
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second183
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second9 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [9, 9]) [9, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 9]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second11 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [9, 11]) [11, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 11]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second13 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [9, 13]) [13, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 13]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [9, 15]) [15, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second18 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [9, 18]) [18, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 18]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second20 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [9, 20]) [20, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 20]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [9, 22]) [22, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [9, 25]) [25, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [9, 27]) [27, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [9, 29]) [29, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [9, 31]) [31, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [9, 43]) [43, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [9, 47]) [47, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [9, 59]) [59, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [9, 63]) [63, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [9, 79]) [79, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second93 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [9, 93]) [93, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 93]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [9, 95]) [95, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [9, 111]) [111, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [9, 127]) [127, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [9, 159]) [159, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [9, 191]) [191, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [9, 223]) [223, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [9, 255]) [255, 9] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [9, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [9]) [9] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [9] = [9, 11, 13, 15, 18, 20, 22, 25, 27, 29, 31, 43, 47, 59, 63, 79, 93, 95, 111, 127, 159, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second9
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second11
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second13
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second18
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second20
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second93
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second10 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [10, 10]) [10, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 10]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second11 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [10, 11]) [11, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 11]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second14 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [10, 14]) [14, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 14]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [10, 15]) [15, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second17 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [10, 17]) [17, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 17]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second20 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [10, 20]) [20, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 20]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second21 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [10, 21]) [21, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [10, 26]) [26, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [10, 27]) [27, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [10, 30]) [30, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [10, 31]) [31, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [10, 43]) [43, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [10, 47]) [47, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [10, 59]) [59, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [10, 63]) [63, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [10, 79]) [79, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [10, 95]) [95, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [10, 111]) [111, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [10, 127]) [127, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second158 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [10, 158]) [158, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 158]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [10, 159]) [159, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [10, 191]) [191, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [10, 223]) [223, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [10, 255]) [255, 10] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [10, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [10]) [10] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [10] = [10, 11, 14, 15, 17, 20, 21, 26, 27, 30, 31, 43, 47, 59, 63, 79, 95, 111, 127, 158, 159, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second10
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second11
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second14
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second17
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second20
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second158
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second11 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [11, 11]) [11, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 11]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second13 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [11, 13]) [13, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 13]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second14 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [11, 14]) [14, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 14]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [11, 15]) [15, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second19 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [11, 19]) [19, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second20 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [11, 20]) [20, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 20]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [11, 23]) [23, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [11, 25]) [25, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [11, 26]) [26, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [11, 27]) [27, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [11, 29]) [29, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [11, 30]) [30, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [11, 31]) [31, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [11, 39]) [39, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [11, 43]) [43, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [11, 47]) [47, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [11, 51]) [51, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [11, 55]) [55, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [11, 59]) [59, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [11, 63]) [63, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [11, 79]) [79, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second93 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [11, 93]) [93, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 93]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [11, 95]) [95, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [11, 111]) [111, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [11, 127]) [127, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second151 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [11, 151]) [151, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 151]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second158 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [11, 158]) [158, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 158]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [11, 159]) [159, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second183 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [11, 183]) [183, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 183]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [11, 191]) [191, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [11, 223]) [223, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [11, 255]) [255, 11] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [11, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [11]) [11] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [11] = [11, 13, 14, 15, 19, 20, 23, 25, 26, 27, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 79, 93, 95, 111, 127, 151, 158, 159, 183, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second11
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second13
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second14
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second20
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second93
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second151
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second158
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second183
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second12 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [12, 12]) [12, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 12]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second13 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [12, 13]) [13, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 13]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second14 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [12, 14]) [14, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 14]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [12, 15]) [15, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second17 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [12, 17]) [17, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 17]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second18 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [12, 18]) [18, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 18]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second19 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [12, 19]) [19, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [12, 28]) [28, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [12, 29]) [29, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [12, 30]) [30, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [12, 31]) [31, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [12, 47]) [47, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [12, 51]) [51, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [12, 63]) [63, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [12, 79]) [79, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second93 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [12, 93]) [93, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 93]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [12, 95]) [95, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [12, 111]) [111, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [12, 127]) [127, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second158 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [12, 158]) [158, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 158]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [12, 159]) [159, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [12, 191]) [191, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [12, 223]) [223, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [12, 255]) [255, 12] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [12, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [12]) [12] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [12] = [12, 13, 14, 15, 17, 18, 19, 28, 29, 30, 31, 47, 51, 63, 79, 93, 95, 111, 127, 158, 159, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second12
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second13
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second14
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second17
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second18
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second93
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second158
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second13 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [13, 13]) [13, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 13]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second14 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [13, 14]) [14, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 14]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [13, 15]) [15, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second18 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [13, 18]) [18, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 18]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second21 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [13, 21]) [21, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [13, 23]) [23, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [13, 25]) [25, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [13, 27]) [27, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [13, 28]) [28, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [13, 29]) [29, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [13, 30]) [30, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [13, 31]) [31, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [13, 39]) [39, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [13, 43]) [43, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [13, 47]) [47, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [13, 55]) [55, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [13, 59]) [59, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [13, 63]) [63, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [13, 79]) [79, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second93 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [13, 93]) [93, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 93]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [13, 95]) [95, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [13, 111]) [111, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [13, 127]) [127, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second151 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [13, 151]) [151, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 151]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second158 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [13, 158]) [158, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 158]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [13, 159]) [159, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second183 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [13, 183]) [183, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 183]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [13, 191]) [191, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [13, 223]) [223, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [13, 255]) [255, 13] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [13, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [13]) [13] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [13] = [13, 14, 15, 18, 21, 23, 25, 27, 28, 29, 30, 31, 39, 43, 47, 55, 59, 63, 79, 93, 95, 111, 127, 151, 158, 159, 183, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second13
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second14
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second18
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second93
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second151
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second158
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second183
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second14 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [14, 14]) [14, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 14]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [14, 15]) [15, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second17 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [14, 17]) [17, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 17]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [14, 22]) [22, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [14, 23]) [23, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [14, 26]) [26, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [14, 27]) [27, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [14, 28]) [28, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [14, 29]) [29, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [14, 30]) [30, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [14, 31]) [31, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [14, 39]) [39, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [14, 43]) [43, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [14, 47]) [47, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [14, 55]) [55, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [14, 59]) [59, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [14, 63]) [63, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [14, 79]) [79, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second93 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [14, 93]) [93, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 93]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [14, 95]) [95, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [14, 111]) [111, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [14, 127]) [127, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second151 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [14, 151]) [151, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 151]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second158 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [14, 158]) [158, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 158]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [14, 159]) [159, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second183 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [14, 183]) [183, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 183]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [14, 191]) [191, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [14, 223]) [223, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [14, 255]) [255, 14] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [14, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [14]) [14] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [14] = [14, 15, 17, 22, 23, 26, 27, 28, 29, 30, 31, 39, 43, 47, 55, 59, 63, 79, 93, 95, 111, 127, 151, 158, 159, 183, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second14
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second17
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second93
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second151
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second158
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second183
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second15 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [15, 15]) [15, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 15]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second19 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [15, 19]) [19, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second21 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [15, 21]) [21, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [15, 22]) [22, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [15, 23]) [23, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [15, 25]) [25, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [15, 26]) [26, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [15, 27]) [27, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [15, 28]) [28, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [15, 29]) [29, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [15, 30]) [30, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [15, 31]) [31, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [15, 39]) [39, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [15, 43]) [43, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [15, 47]) [47, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [15, 51]) [51, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [15, 55]) [55, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [15, 59]) [59, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [15, 63]) [63, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [15, 79]) [79, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second93 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [15, 93]) [93, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 93]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [15, 95]) [95, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [15, 111]) [111, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [15, 127]) [127, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second151 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [15, 151]) [151, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 151]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second158 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [15, 158]) [158, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 158]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [15, 159]) [159, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second183 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [15, 183]) [183, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 183]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [15, 191]) [191, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [15, 223]) [223, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [15, 255]) [255, 15] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [15, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [15]) [15] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [15] = [15, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 79, 93, 95, 111, 127, 151, 158, 159, 183, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second15
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second93
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second151
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second158
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second183
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second17 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [17, 17]) [17, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 17]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second19 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [17, 19]) [19, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second21 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [17, 21]) [21, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [17, 23]) [23, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [17, 25]) [25, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [17, 27]) [27, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [17, 29]) [29, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [17, 31]) [31, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [17, 51]) [51, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [17, 55]) [55, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [17, 59]) [59, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [17, 63]) [63, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second93 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [17, 93]) [93, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 93]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [17, 95]) [95, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [17, 127]) [127, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second151 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [17, 151]) [151, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 151]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [17, 159]) [159, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second183 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [17, 183]) [183, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 183]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [17, 191]) [191, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [17, 223]) [223, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [17, 255]) [255, 17] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [17, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [17]) [17] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [17] = [17, 19, 21, 23, 25, 27, 29, 31, 51, 55, 59, 63, 93, 95, 127, 151, 159, 183, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second17
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second93
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second151
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second183
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second18 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [18, 18]) [18, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 18]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second19 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [18, 19]) [19, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [18, 22]) [22, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [18, 23]) [23, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [18, 26]) [26, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [18, 27]) [27, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [18, 30]) [30, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [18, 31]) [31, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [18, 51]) [51, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [18, 55]) [55, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [18, 59]) [59, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [18, 63]) [63, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [18, 95]) [95, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [18, 127]) [127, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second151 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [18, 151]) [151, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 151]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second158 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [18, 158]) [158, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 158]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [18, 159]) [159, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second183 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [18, 183]) [183, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 183]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [18, 191]) [191, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [18, 223]) [223, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [18, 255]) [255, 18] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [18, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [18]) [18] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [18] = [18, 19, 22, 23, 26, 27, 30, 31, 51, 55, 59, 63, 95, 127, 151, 158, 159, 183, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second18
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second151
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second158
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second183
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second19 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [19, 19]) [19, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 19]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second21 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [19, 21]) [21, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [19, 22]) [22, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [19, 23]) [23, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [19, 25]) [25, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [19, 26]) [26, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [19, 27]) [27, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [19, 29]) [29, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [19, 30]) [30, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [19, 31]) [31, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [19, 39]) [39, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [19, 43]) [43, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [19, 47]) [47, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [19, 51]) [51, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [19, 55]) [55, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [19, 59]) [59, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [19, 63]) [63, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [19, 79]) [79, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second93 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [19, 93]) [93, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 93]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [19, 95]) [95, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [19, 111]) [111, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [19, 127]) [127, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second151 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [19, 151]) [151, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 151]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second158 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [19, 158]) [158, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 158]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [19, 159]) [159, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second183 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [19, 183]) [183, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 183]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [19, 191]) [191, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [19, 223]) [223, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [19, 255]) [255, 19] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [19, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [19]) [19] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [19] = [19, 21, 22, 23, 25, 26, 27, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 79, 93, 95, 111, 127, 151, 158, 159, 183, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second19
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second93
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second151
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second158
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second183
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second20 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [20, 20]) [20, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 20]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second21 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [20, 21]) [21, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [20, 22]) [22, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [20, 23]) [23, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [20, 28]) [28, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [20, 29]) [29, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [20, 30]) [30, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [20, 31]) [31, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [20, 43]) [43, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [20, 55]) [55, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [20, 63]) [63, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second93 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [20, 93]) [93, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 93]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [20, 95]) [95, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [20, 127]) [127, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second151 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [20, 151]) [151, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 151]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second158 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [20, 158]) [158, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 158]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [20, 159]) [159, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second183 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [20, 183]) [183, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 183]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [20, 191]) [191, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [20, 223]) [223, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [20, 255]) [255, 20] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [20, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [20]) [20] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [20] = [20, 21, 22, 23, 28, 29, 30, 31, 43, 55, 63, 93, 95, 127, 151, 158, 159, 183, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second20
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second93
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second151
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second158
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second183
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second21 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [21, 21]) [21, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 21]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [21, 22]) [22, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [21, 23]) [23, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [21, 25]) [25, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [21, 27]) [27, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [21, 28]) [28, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [21, 29]) [29, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [21, 30]) [30, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [21, 31]) [31, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [21, 39]) [39, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [21, 47]) [47, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [21, 51]) [51, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [21, 55]) [55, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [21, 59]) [59, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [21, 63]) [63, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [21, 79]) [79, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second93 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [21, 93]) [93, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 93]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [21, 95]) [95, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [21, 111]) [111, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [21, 127]) [127, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second151 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [21, 151]) [151, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 151]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second158 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [21, 158]) [158, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 158]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [21, 159]) [159, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second183 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [21, 183]) [183, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 183]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [21, 191]) [191, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [21, 223]) [223, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [21, 255]) [255, 21] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [21, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [21]) [21] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [21] = [21, 22, 23, 25, 27, 28, 29, 30, 31, 39, 47, 51, 55, 59, 63, 79, 93, 95, 111, 127, 151, 158, 159, 183, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second21
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second93
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second151
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second158
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second183
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second22 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [22, 22]) [22, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 22]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [22, 23]) [23, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [22, 26]) [26, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [22, 27]) [27, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [22, 28]) [28, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [22, 29]) [29, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [22, 30]) [30, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [22, 31]) [31, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [22, 39]) [39, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [22, 47]) [47, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [22, 51]) [51, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [22, 55]) [55, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [22, 59]) [59, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [22, 63]) [63, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [22, 79]) [79, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second93 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [22, 93]) [93, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 93]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [22, 95]) [95, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [22, 111]) [111, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [22, 127]) [127, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second151 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [22, 151]) [151, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 151]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second158 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [22, 158]) [158, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 158]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [22, 159]) [159, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second183 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [22, 183]) [183, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 183]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [22, 191]) [191, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [22, 223]) [223, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [22, 255]) [255, 22] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [22, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [22]) [22] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [22] = [22, 23, 26, 27, 28, 29, 30, 31, 39, 47, 51, 55, 59, 63, 79, 93, 95, 111, 127, 151, 158, 159, 183, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second22
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second93
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second151
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second158
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second183
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second23 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [23, 23]) [23, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 23]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [23, 25]) [25, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [23, 26]) [26, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [23, 27]) [27, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [23, 28]) [28, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [23, 29]) [29, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [23, 30]) [30, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [23, 31]) [31, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [23, 39]) [39, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [23, 43]) [43, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [23, 47]) [47, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [23, 51]) [51, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [23, 55]) [55, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [23, 59]) [59, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [23, 63]) [63, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [23, 79]) [79, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second93 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [23, 93]) [93, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 93]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [23, 95]) [95, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [23, 111]) [111, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [23, 127]) [127, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second151 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [23, 151]) [151, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 151]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second158 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [23, 158]) [158, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 158]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [23, 159]) [159, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second183 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [23, 183]) [183, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 183]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [23, 191]) [191, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [23, 223]) [223, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [23, 255]) [255, 23] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [23, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [23]) [23] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [23] = [23, 25, 26, 27, 28, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 79, 93, 95, 111, 127, 151, 158, 159, 183, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second23
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second93
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second151
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second158
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second183
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Second24 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [24, 24]) [24, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 24]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [24, 25]) [25, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [24, 26]) [26, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [24, 27]) [27, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [24, 28]) [28, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [24, 29]) [29, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [24, 30]) [30, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [24, 31]) [31, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [24, 39]) [39, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [24, 59]) [59, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [24, 63]) [63, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Second93 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [24, 93]) [93, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 93]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [24, 95]) [95, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [24, 127]) [127, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Second158 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [24, 158]) [158, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 158]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [24, 159]) [159, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [24, 191]) [191, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [24, 223]) [223, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [24, 255]) [255, 24] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [24, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [24]) [24] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [24] = [24, 25, 26, 27, 28, 29, 30, 31, 39, 59, 63, 93, 95, 127, 158, 159, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Second24
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Second93
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Second158
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second25 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [25, 25]) [25, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 25]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [25, 26]) [26, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [25, 27]) [27, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [25, 28]) [28, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [25, 29]) [29, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [25, 30]) [30, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [25, 31]) [31, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [25, 43]) [43, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [25, 47]) [47, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [25, 51]) [51, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [25, 55]) [55, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [25, 59]) [59, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [25, 63]) [63, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [25, 79]) [79, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second93 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [25, 93]) [93, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 93]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [25, 95]) [95, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [25, 111]) [111, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [25, 127]) [127, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second151 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [25, 151]) [151, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 151]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second158 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [25, 158]) [158, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 158]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [25, 159]) [159, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second183 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [25, 183]) [183, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 183]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [25, 191]) [191, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [25, 223]) [223, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [25, 255]) [255, 25] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [25, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [25]) [25] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [25] = [25, 26, 27, 28, 29, 30, 31, 43, 47, 51, 55, 59, 63, 79, 93, 95, 111, 127, 151, 158, 159, 183, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second25
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second93
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second151
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second158
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second183
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second26 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [26, 26]) [26, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 26]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [26, 27]) [27, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [26, 28]) [28, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [26, 29]) [29, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [26, 30]) [30, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [26, 31]) [31, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [26, 43]) [43, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [26, 47]) [47, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [26, 51]) [51, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [26, 55]) [55, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [26, 59]) [59, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [26, 63]) [63, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [26, 79]) [79, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second93 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [26, 93]) [93, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 93]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [26, 95]) [95, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [26, 111]) [111, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [26, 127]) [127, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second151 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [26, 151]) [151, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 151]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second158 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [26, 158]) [158, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 158]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [26, 159]) [159, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second183 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [26, 183]) [183, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 183]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [26, 191]) [191, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [26, 223]) [223, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [26, 255]) [255, 26] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [26, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [26]) [26] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [26] = [26, 27, 28, 29, 30, 31, 43, 47, 51, 55, 59, 63, 79, 93, 95, 111, 127, 151, 158, 159, 183, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second26
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second93
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second151
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second158
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second183
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second27 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [27, 27]) [27, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 27]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [27, 28]) [28, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [27, 29]) [29, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [27, 30]) [30, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [27, 31]) [31, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [27, 39]) [39, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [27, 43]) [43, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [27, 47]) [47, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [27, 51]) [51, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [27, 55]) [55, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [27, 59]) [59, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [27, 63]) [63, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [27, 79]) [79, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second93 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [27, 93]) [93, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 93]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [27, 95]) [95, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [27, 111]) [111, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [27, 127]) [127, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second151 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [27, 151]) [151, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 151]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second158 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [27, 158]) [158, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 158]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [27, 159]) [159, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second183 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [27, 183]) [183, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 183]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [27, 191]) [191, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [27, 223]) [223, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [27, 255]) [255, 27] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [27, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [27]) [27] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [27] = [27, 28, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 79, 93, 95, 111, 127, 151, 158, 159, 183, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second27
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second93
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second151
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second158
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second183
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second28 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [28, 28]) [28, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 28]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [28, 29]) [29, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [28, 30]) [30, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [28, 31]) [31, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [28, 47]) [47, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [28, 55]) [55, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [28, 59]) [59, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [28, 63]) [63, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [28, 79]) [79, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second93 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [28, 93]) [93, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 93]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [28, 95]) [95, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [28, 111]) [111, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [28, 127]) [127, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second151 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [28, 151]) [151, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 151]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second158 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [28, 158]) [158, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 158]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [28, 159]) [159, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second183 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [28, 183]) [183, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 183]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [28, 191]) [191, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [28, 223]) [223, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [28, 255]) [255, 28] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [28, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [28]) [28] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [28] = [28, 29, 30, 31, 47, 55, 59, 63, 79, 93, 95, 111, 127, 151, 158, 159, 183, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second28
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second93
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second151
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second158
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second183
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second29 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [29, 29]) [29, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 29]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [29, 30]) [30, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [29, 31]) [31, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [29, 39]) [39, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [29, 43]) [43, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [29, 47]) [47, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [29, 51]) [51, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [29, 55]) [55, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [29, 59]) [59, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [29, 63]) [63, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [29, 79]) [79, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second93 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [29, 93]) [93, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 93]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [29, 95]) [95, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [29, 111]) [111, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [29, 127]) [127, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second151 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [29, 151]) [151, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 151]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second158 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [29, 158]) [158, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 158]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [29, 159]) [159, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second183 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [29, 183]) [183, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 183]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [29, 191]) [191, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [29, 223]) [223, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [29, 255]) [255, 29] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [29, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [29]) [29] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [29] = [29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 79, 93, 95, 111, 127, 151, 158, 159, 183, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second29
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second93
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second151
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second158
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second183
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second30 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [30, 30]) [30, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 30]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [30, 31]) [31, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [30, 39]) [39, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [30, 43]) [43, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [30, 47]) [47, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [30, 51]) [51, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [30, 55]) [55, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [30, 59]) [59, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [30, 63]) [63, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [30, 79]) [79, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second93 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [30, 93]) [93, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 93]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [30, 95]) [95, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [30, 111]) [111, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [30, 127]) [127, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second151 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [30, 151]) [151, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 151]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second158 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [30, 158]) [158, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 158]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [30, 159]) [159, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second183 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [30, 183]) [183, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 183]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [30, 191]) [191, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [30, 223]) [223, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [30, 255]) [255, 30] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [30, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [30]) [30] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [30] = [30, 31, 39, 43, 47, 51, 55, 59, 63, 79, 93, 95, 111, 127, 151, 158, 159, 183, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second30
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second93
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second151
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second158
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second183
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second31 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [31, 31]) [31, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 31]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [31, 39]) [39, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [31, 43]) [43, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [31, 47]) [47, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [31, 51]) [51, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [31, 55]) [55, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [31, 59]) [59, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [31, 63]) [63, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [31, 79]) [79, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second93 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [31, 93]) [93, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 93]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [31, 95]) [95, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [31, 111]) [111, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [31, 127]) [127, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second151 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [31, 151]) [151, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 151]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second158 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [31, 158]) [158, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 158]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [31, 159]) [159, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second183 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [31, 183]) [183, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 183]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [31, 191]) [191, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [31, 223]) [223, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [31, 255]) [255, 31] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [31, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [31]) [31] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [31] = [31, 39, 43, 47, 51, 55, 59, 63, 79, 93, 95, 111, 127, 151, 158, 159, 183, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second31
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second93
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second151
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second158
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second183
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First39Second39 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [39, 39]) [39, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 39]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First39Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [39, 47]) [47, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First39Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [39, 55]) [55, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First39Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [39, 63]) [63, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First39Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [39, 79]) [79, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First39Second93 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [39, 93]) [93, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 93]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First39Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [39, 95]) [95, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First39Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [39, 111]) [111, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First39Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [39, 127]) [127, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First39Second151 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [39, 151]) [151, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 151]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First39Second158 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [39, 158]) [158, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 158]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First39Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [39, 159]) [159, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First39Second183 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [39, 183]) [183, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 183]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First39Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [39, 191]) [191, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First39Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [39, 223]) [223, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First39Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [39, 255]) [255, 39] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [39, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First39Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [39]) [39] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [39] = [39, 47, 55, 63, 79, 93, 95, 111, 127, 151, 158, 159, 183, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First39Second39
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First39Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First39Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First39Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First39Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First39Second93
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First39Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First39Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First39Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First39Second151
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First39Second158
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First39Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First39Second183
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First39Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First39Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First39Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First39Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First43Second43 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [43, 43]) [43, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 43]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First43Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [43, 47]) [47, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First43Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [43, 59]) [59, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First43Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [43, 63]) [63, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First43Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [43, 79]) [79, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First43Second93 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [43, 93]) [93, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 93]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First43Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [43, 95]) [95, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First43Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [43, 111]) [111, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First43Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [43, 127]) [127, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First43Second151 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [43, 151]) [151, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 151]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First43Second158 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [43, 158]) [158, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 158]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First43Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [43, 159]) [159, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First43Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [43, 191]) [191, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First43Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [43, 223]) [223, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First43Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [43, 255]) [255, 43] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [43, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First43Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [43]) [43] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [43] = [43, 47, 59, 63, 79, 93, 95, 111, 127, 151, 158, 159, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First43Second43
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First43Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First43Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First43Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First43Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First43Second93
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First43Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First43Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First43Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First43Second151
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First43Second158
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First43Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First43Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First43Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First43Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First43Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First47Second47 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [47, 47]) [47, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 47]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First47Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [47, 55]) [55, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First47Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [47, 59]) [59, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First47Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [47, 63]) [63, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First47Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [47, 79]) [79, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First47Second93 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [47, 93]) [93, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 93]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First47Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [47, 95]) [95, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First47Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [47, 111]) [111, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First47Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [47, 127]) [127, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First47Second151 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [47, 151]) [151, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 151]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First47Second158 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [47, 158]) [158, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 158]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First47Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [47, 159]) [159, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First47Second183 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [47, 183]) [183, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 183]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First47Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [47, 191]) [191, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First47Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [47, 223]) [223, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First47Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [47, 255]) [255, 47] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [47, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First47Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [47]) [47] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [47] = [47, 55, 59, 63, 79, 93, 95, 111, 127, 151, 158, 159, 183, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First47Second47
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First47Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First47Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First47Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First47Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First47Second93
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First47Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First47Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First47Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First47Second151
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First47Second158
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First47Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First47Second183
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First47Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First47Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First47Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First47Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First51Second51 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [51, 51]) [51, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 51]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First51Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [51, 55]) [55, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First51Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [51, 59]) [59, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First51Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [51, 63]) [63, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First51Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [51, 79]) [79, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First51Second93 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [51, 93]) [93, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 93]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First51Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [51, 95]) [95, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First51Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [51, 127]) [127, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First51Second151 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [51, 151]) [151, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 151]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First51Second158 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [51, 158]) [158, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 158]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First51Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [51, 159]) [159, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First51Second183 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [51, 183]) [183, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 183]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First51Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [51, 191]) [191, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First51Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [51, 223]) [223, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First51Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [51, 255]) [255, 51] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [51, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First51Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [51]) [51] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [51] = [51, 55, 59, 63, 79, 93, 95, 127, 151, 158, 159, 183, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First51Second51
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First51Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First51Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First51Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First51Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First51Second93
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First51Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First51Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First51Second151
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First51Second158
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First51Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First51Second183
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First51Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First51Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First51Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First51Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First55Second55 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [55, 55]) [55, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 55]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First55Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [55, 59]) [59, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First55Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [55, 63]) [63, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First55Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [55, 79]) [79, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First55Second93 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [55, 93]) [93, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 93]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First55Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [55, 95]) [95, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First55Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [55, 111]) [111, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First55Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [55, 127]) [127, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First55Second151 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [55, 151]) [151, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 151]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First55Second158 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [55, 158]) [158, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 158]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First55Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [55, 159]) [159, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First55Second183 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [55, 183]) [183, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 183]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First55Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [55, 191]) [191, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First55Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [55, 223]) [223, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First55Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [55, 255]) [255, 55] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [55, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First55Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [55]) [55] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [55] = [55, 59, 63, 79, 93, 95, 111, 127, 151, 158, 159, 183, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First55Second55
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First55Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First55Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First55Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First55Second93
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First55Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First55Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First55Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First55Second151
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First55Second158
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First55Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First55Second183
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First55Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First55Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First55Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First55Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First59Second59 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [59, 59]) [59, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 59]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First59Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [59, 63]) [63, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First59Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [59, 79]) [79, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First59Second93 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [59, 93]) [93, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 93]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First59Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [59, 95]) [95, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First59Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [59, 111]) [111, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First59Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [59, 127]) [127, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First59Second151 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [59, 151]) [151, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 151]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First59Second158 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [59, 158]) [158, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 158]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First59Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [59, 159]) [159, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First59Second183 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [59, 183]) [183, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 183]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First59Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [59, 191]) [191, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First59Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [59, 223]) [223, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First59Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [59, 255]) [255, 59] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [59, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First59Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [59]) [59] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [59] = [59, 63, 79, 93, 95, 111, 127, 151, 158, 159, 183, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First59Second59
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First59Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First59Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First59Second93
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First59Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First59Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First59Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First59Second151
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First59Second158
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First59Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First59Second183
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First59Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First59Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First59Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First59Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First63Second63 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [63, 63]) [63, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 63]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First63Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [63, 79]) [79, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First63Second93 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [63, 93]) [93, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 93]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First63Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [63, 95]) [95, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First63Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [63, 111]) [111, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First63Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [63, 127]) [127, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First63Second151 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [63, 151]) [151, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 151]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First63Second158 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [63, 158]) [158, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 158]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First63Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [63, 159]) [159, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First63Second183 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [63, 183]) [183, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 183]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First63Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [63, 191]) [191, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First63Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [63, 223]) [223, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First63Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [63, 255]) [255, 63] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [63, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First63Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [63]) [63] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [63] = [63, 79, 93, 95, 111, 127, 151, 158, 159, 183, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First63Second63
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First63Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First63Second93
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First63Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First63Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First63Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First63Second151
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First63Second158
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First63Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First63Second183
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First63Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First63Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First63Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First63Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First79Second79 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [79, 79]) [79, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 79]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First79Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [79, 95]) [95, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First79Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [79, 111]) [111, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First79Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [79, 127]) [127, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First79Second151 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [79, 151]) [151, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 151]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First79Second158 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [79, 158]) [158, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 158]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First79Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [79, 159]) [159, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First79Second183 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [79, 183]) [183, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 183]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First79Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [79, 191]) [191, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First79Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [79, 223]) [223, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First79Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [79, 255]) [255, 79] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [79, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First79Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [79]) [79] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [79] = [79, 95, 111, 127, 151, 158, 159, 183, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First79Second79
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First79Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First79Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First79Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First79Second151
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First79Second158
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First79Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First79Second183
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First79Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First79Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First79Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First79Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First93Second93 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [93, 93]) [93, 93] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [93, 93]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First93Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [93, 95]) [95, 93] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [93, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First93Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [93, 127]) [127, 93] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [93, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First93Second151 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [93, 151]) [151, 93] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [93, 151]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First93Second158 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [93, 158]) [158, 93] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [93, 158]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First93Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [93, 159]) [159, 93] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [93, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First93Second183 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [93, 183]) [183, 93] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [93, 183]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First93Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [93, 191]) [191, 93] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [93, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First93Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [93, 223]) [223, 93] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [93, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First93Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [93, 255]) [255, 93] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [93, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First93Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [93]) [93] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [93] = [93, 95, 127, 151, 158, 159, 183, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First93Second93
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First93Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First93Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First93Second151
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First93Second158
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First93Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First93Second183
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First93Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First93Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First93Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First93Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First95Second95 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [95, 95]) [95, 95] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 95]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First95Second111 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [95, 111]) [111, 95] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 111]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First95Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [95, 127]) [127, 95] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First95Second151 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [95, 151]) [151, 95] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 151]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First95Second158 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [95, 158]) [158, 95] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 158]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First95Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [95, 159]) [159, 95] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First95Second183 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [95, 183]) [183, 95] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 183]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First95Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [95, 191]) [191, 95] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First95Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [95, 223]) [223, 95] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First95Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [95, 255]) [255, 95] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [95, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First95Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [95]) [95] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [95] = [95, 111, 127, 151, 158, 159, 183, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First95Second95
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First95Second111
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First95Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First95Second151
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First95Second158
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First95Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First95Second183
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First95Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First95Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First95Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First95Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First111Second151 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [111, 151]) [151, 111] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [111, 151]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First111Second158 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [111, 158]) [158, 111] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [111, 158]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First111Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [111, 159]) [159, 111] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [111, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First111Second183 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [111, 183]) [183, 111] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [111, 183]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First111Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [111, 191]) [191, 111] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [111, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First111Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [111, 223]) [223, 111] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [111, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First111Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [111]) [111] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [111] = [151, 158, 159, 183, 191, 223] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First111Second151
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First111Second158
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First111Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First111Second183
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First111Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First111Second223

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First111Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First127Second127 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [127, 127]) [127, 127] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [127, 127]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First127Second151 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [127, 151]) [151, 127] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [127, 151]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First127Second158 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [127, 158]) [158, 127] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [127, 158]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First127Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [127, 159]) [159, 127] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [127, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First127Second183 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [127, 183]) [183, 127] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [127, 183]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First127Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [127, 191]) [191, 127] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [127, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First127Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [127, 223]) [223, 127] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [127, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First127Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [127, 255]) [255, 127] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [127, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First127Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [127]) [127] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [127] = [127, 151, 158, 159, 183, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First127Second127
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First127Second151
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First127Second158
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First127Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First127Second183
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First127Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First127Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First127Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First127Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First151Second151 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [151, 151]) [151, 151] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [151, 151]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First151Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [151, 159]) [159, 151] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [151, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First151Second183 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [151, 183]) [183, 151] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [151, 183]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First151Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [151, 191]) [191, 151] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [151, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First151Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [151, 223]) [223, 151] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [151, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First151Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [151, 255]) [255, 151] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [151, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First151Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [151]) [151] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [151] = [151, 159, 183, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First151Second151
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First151Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First151Second183
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First151Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First151Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First151Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First151Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First158Second158 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [158, 158]) [158, 158] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [158, 158]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First158Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [158, 159]) [159, 158] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [158, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First158Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [158, 191]) [191, 158] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [158, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First158Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [158, 223]) [223, 158] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [158, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First158Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [158, 255]) [255, 158] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [158, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First158Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [158]) [158] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [158] = [158, 159, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First158Second158
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First158Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First158Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First158Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First158Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First158Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First159Second159 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [159, 159]) [159, 159] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [159, 159]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First159Second183 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [159, 183]) [183, 159] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [159, 183]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First159Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [159, 191]) [191, 159] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [159, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First159Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [159, 223]) [223, 159] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [159, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First159Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [159, 255]) [255, 159] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [159, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First159Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [159]) [159] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [159] = [159, 183, 191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First159Second159
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First159Second183
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First159Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First159Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First159Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First159Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First183Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [183, 223]) [223, 183] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [183, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First183Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [183]) [183] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [183] = [223] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First183Second223

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First183Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First191Second191 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [191, 191]) [191, 191] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [191, 191]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First191Second223 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [191, 223]) [223, 191] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [191, 223]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First191Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [191, 255]) [255, 191] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [191, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First191Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [191]) [191] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [191] = [191, 223, 255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First191Second191
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First191Second223
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First191Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First191Scanned

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First223Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [223]) [223] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [223] = [] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First223Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First255Second255 :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 2 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [255, 255]) [255, 255] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  refine scanFilteredLast_two_of_supported (width := 8) (earlier := [255, 255]) ?_ ?_
  · decide +kernel
  · intro c d sparse
    simp only [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check, sparse, Bool.not_false, Bool.true_or, Bool.or_true]

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First255Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 3 (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [255]) [255] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro chosen present
  have options : FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22After [255] = [255] := by decide +kernel
  rw [options] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First255Second255

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First255Scanned

private theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Scanned :
    scanFilteredLast FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache 4 FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Options [] FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22RouteCheck = true := by
  rw [scanFilteredLast.eq_3]
  apply List.all_eq_true.mpr
  intro first present
  change first ∈ [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 39, 43, 47, 51, 55, 59, 63, 79, 93, 95, 111, 127, 151, 158, 159, 183, 191, 223, 255] at present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First3Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First5Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First6Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First7Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First9Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First10Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First11Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First12Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First13Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First14Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First15Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First17Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First18Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First19Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First20Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First21Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First22Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First23Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First24Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First25Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First26Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First27Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First28Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First29Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First30Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First31Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First39Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First43Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First47Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First51Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First55Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First59Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First63Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First79Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First93Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First95Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First111Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First127Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First151Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First158Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First159Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First183Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First191Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First223Scanned
  · exact FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22First255Scanned

theorem FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Verified
    (witnesses : List RankPrefixWitness) :
    scanFilteredLast (commonCache FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower) 4 (upperChoices FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower) []
      (fun upper => rankPrefixRejects witnesses upper ||
        prunedMixedLeaf 8 12 (lowDimensionalPairPartitionCheck 2 12)
          lowDim534IndexedBank (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Prepare upper) FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Lower upper) = true := by
  rw [FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Cache_eq, FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Options_eq]
  refine scanFilteredLast_mono (fun upper accepted => ?_) FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Scanned
  rcases Bool.or_eq_true_iff.mp accepted with archived | accepted
  · exact Bool.or_eq_true_iff.mpr (Or.inr (FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Archive_sound archived))
  unfold FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Check at accepted
  unfold prunedMixedLeaf
  simp only [noPrincipalUpper_eq_list]
  simp only [Bool.or_eq_true_iff] at accepted ⊢
  grind

#print axioms FiniteTopologyR865OrdinaryFour534ForcedTop3_13_22Verified

end FiniteTopology.HighTarget
