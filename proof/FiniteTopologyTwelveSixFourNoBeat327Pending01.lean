module

public import FiniteTopologyTwelveSixFourNoBeat327Data

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeTwoSeven

open Topology ObstructionStructure WeakDeletionLevelLayouts R490FloorChecks
open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Prefix

theorem pendingChecked01 : pendingRows01.all (pendingCheck targets) = true := by
  decide +kernel

#print axioms pendingChecked01

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeTwoSeven
