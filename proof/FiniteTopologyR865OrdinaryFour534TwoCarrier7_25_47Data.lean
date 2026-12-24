module

public import FiniteTopologyLSWeakDeletionSortedLayerSupportedUpperFibre
public import FiniteTopologyLSWeakDeletionHighTargetLowDimensionalPairGraph
public import FiniteTopologyLSWeakDeletionSortedLayerUpperMaskList
public import FiniteTopologyLSWeakDeletionSortedLayerPrunedMixedSupport

@[expose] public section
namespace FiniteTopology.HighTarget

open SortedLayerCatalogue ObstructionStructure

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def FiniteTopologyR865OrdinaryFour534TwoCarrier7_25_47Lower : Rows := [0, 0, 0, 0, 0, 7, 25, 47]

def FiniteTopologyR865OrdinaryFour534TwoCarrier7_25_47Options : List Nat := [3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 47, 55, 63, 91, 93, 95, 127, 191, 255]

def FiniteTopologyR865OrdinaryFour534TwoCarrier7_25_47Cache : Array Bool := #[false, true, true, false, true, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, true, true, false, false, false, false, false, false, true, true, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, true, false, true, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, true, false, true, false, true, false, true, false]

theorem FiniteTopologyR865OrdinaryFour534TwoCarrier7_25_47Options_eq : upperChoices FiniteTopologyR865OrdinaryFour534TwoCarrier7_25_47Lower = FiniteTopologyR865OrdinaryFour534TwoCarrier7_25_47Options := by
  decide +kernel

theorem FiniteTopologyR865OrdinaryFour534TwoCarrier7_25_47Cache_eq : commonCache FiniteTopologyR865OrdinaryFour534TwoCarrier7_25_47Lower = FiniteTopologyR865OrdinaryFour534TwoCarrier7_25_47Cache := by
  decide +kernel

def FiniteTopologyR865OrdinaryFour534TwoCarrier7_25_47Following (options : List Nat) (chosen : Nat) : List Nat :=
  options.filter fun later => decide (chosen ≤ later) && compatible FiniteTopologyR865OrdinaryFour534TwoCarrier7_25_47Cache chosen later

def FiniteTopologyR865OrdinaryFour534TwoCarrier7_25_47After (prior : Rows) : List Nat :=
  prior.foldl FiniteTopologyR865OrdinaryFour534TwoCarrier7_25_47Following FiniteTopologyR865OrdinaryFour534TwoCarrier7_25_47Options

def FiniteTopologyR865OrdinaryFour534TwoCarrier7_25_47Check (upper : Rows) : Bool :=
  !(twiceCovered 8 (upper.foldl addCoverage (0,0))) ||
    let above := transposeRows (FiniteTopologyR865OrdinaryFour534TwoCarrier7_25_47Lower ++ upper)
    !(noPrincipalUpperList 12 above) || lowDimensionalPairPartitionCheck 2 12 above

#print axioms FiniteTopologyR865OrdinaryFour534TwoCarrier7_25_47Cache_eq
#print axioms FiniteTopologyR865OrdinaryFour534TwoCarrier7_25_47Options_eq

end FiniteTopology.HighTarget
