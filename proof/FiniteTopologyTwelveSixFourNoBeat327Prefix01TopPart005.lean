module

public import FiniteTopologyTwelveSixFourNoBeat327Data

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeTwoSeven

open WeakDeletionLevelLayouts R490FloorChecks R490FloorChecks.CoverGate
open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Prefix
open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual

theorem prefix01TopPart005 :
    allCoverTopsSorted 5 [(7, 7), (15, 12), (23, 18), (31, 24)] 7 ⟨7, 1⟩ (fun tail => archivedRowCheck 3 7 buckets (rowsFromLowerFast 12 ([0, 0, 0, 3, 5] ++ [] ++ tail))) = true := by
  decide +kernel

#print axioms prefix01TopPart005

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeTwoSeven
