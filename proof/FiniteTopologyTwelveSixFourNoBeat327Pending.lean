module

public import FiniteTopologyTwelveSixFourNoBeat327Pending00
public import FiniteTopologyTwelveSixFourNoBeat327Pending01
public import FiniteTopologyTwelveSixFourNoBeat327Pending02
public import FiniteTopologyTwelveSixFourNoBeat327Pending03
public import FiniteTopologyTwelveSixFourNoBeat327Pending04
public import FiniteTopologyTwelveSixFourNoBeat327Pending05

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeTwoSeven

open Topology ObstructionStructure WeakDeletionLevelLayouts R490FloorChecks
open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Prefix

theorem pending_checked : pendingRows.all (pendingCheck targets) = true := by
  simp only [pendingRows, List.all_append, pendingChecked00, pendingChecked01, pendingChecked02, pendingChecked03, pendingChecked04, pendingChecked05, Bool.and_self]

theorem pending_count : pendingRows.length = 72 := by decide +kernel

theorem target_count : targets.length = 38 := by decide +kernel

#print axioms pending_checked
#print axioms pending_count
#print axioms target_count

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeTwoSeven
