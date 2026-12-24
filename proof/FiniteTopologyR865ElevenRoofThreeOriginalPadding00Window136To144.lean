module

public import FiniteTopologyR865ElevenRoofThreeOriginalPadding00Data

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualUncoveredThreeRoofMaximalOrdinaryThreePadding00

open Topology ThirteenExceptionalTenCoreMarkCheck
set_option maxRecDepth 120000
set_option maxHeartbeats 0

theorem originalPaddingRows136To144 :
    (rows1.extract 136 144).all (fun row =>
      orderCheck 12 row && markedCutCheck 12 markedRows row) = true := by
  rw [← Array.all_toList]
  decide +kernel

#print axioms originalPaddingRows136To144

end FiniteTopology.ThirteenElevenActualUncoveredThreeRoofMaximalOrdinaryThreePadding00
