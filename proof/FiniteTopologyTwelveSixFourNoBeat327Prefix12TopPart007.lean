module

public import FiniteTopologyTwelveSixFourNoBeat327Data

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeTwoSeven

open WeakDeletionLevelLayouts R490FloorChecks R490FloorChecks.CoverGate
open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Prefix
open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual

theorem prefix12TopPart007 :
    allCoverTopsSorted 5 [(5, 5), (6, 6), (7, 7), (15, 9), (23, 17), (30, 24), (31, 25)] 4 ⟨7, 7⟩ (fun tail => archivedRowCheck 3 7 buckets (rowsFromLowerFast 12 ([0, 0, 0, 6, 6] ++ [5, 5, 5] ++ tail))) = true := by
  decide +kernel

#print axioms prefix12TopPart007

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeTwoSeven
