module

public import FiniteTopologyTwelveSixFourNoBeat336Data
public import FiniteTopologyTwelveSixFourPairTemplateCut

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeThreeSix

open WeakDeletionLevelLayouts R490FloorChecks.CoverGate
open FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Prefix

theorem prefix082CutPart0000 :
    coverTopsWithCut 6 [(3, 3), (5, 5), (6, 6), (7, 7), (15, 9), (23, 17), (30, 24), (31, 25), (39, 33), (46, 40), (47, 41), (54, 48), (55, 49), (62, 56), (63, 57)] 3 ⟨7, 7⟩
      (fun tail => findsPairTemplate [0, 0, 0, 6, 6, 6] ([3, 3, 3] ++ tail))
      (fun tail => sixTipTailCheck 3 buckets [0, 0, 0, 6, 6, 6] ([3, 3, 3] ++ tail)) = true := by
  decide +kernel

#print axioms prefix082CutPart0000

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual.ThreeThreeSix
