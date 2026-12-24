module

public import FiniteTopologyTwelveSixFourNoBeat327Data

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeTwoSeven

open WeakDeletionLevelLayouts R490FloorChecks R490FloorChecks.CoverGate
open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Prefix
open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual

theorem prefix00TopPart011 :
    allCoverTopsSorted 5 [(6, 6), (7, 7), (15, 12), (23, 20), (27, 24), (31, 28)] 5 ⟨7, 7⟩ (fun tail => archivedRowCheck 3 7 buckets (rowsFromLowerFast 12 ([0, 0, 0, 3, 3] ++ [6, 6] ++ tail))) = true := by
  decide +kernel

#print axioms prefix00TopPart011

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeTwoSeven
