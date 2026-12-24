module

public import FiniteTopologyTwelveSixFourNoBeat327Data

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeTwoSeven

open WeakDeletionLevelLayouts R490FloorChecks R490FloorChecks.CoverGate
open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Prefix
open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual

theorem prefix02TopPart000 :
    allCoverTopsSorted 5 [(3, 3), (5, 5), (6, 6), (7, 7), (15, 12), (23, 17), (31, 24)] 5 ⟨7, 3⟩ (fun tail => archivedRowCheck 3 7 buckets (rowsFromLowerFast 12 ([0, 0, 0, 3, 6] ++ [3, 3] ++ tail))) = true := by
  decide +kernel

#print axioms prefix02TopPart000

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeTwoSeven
