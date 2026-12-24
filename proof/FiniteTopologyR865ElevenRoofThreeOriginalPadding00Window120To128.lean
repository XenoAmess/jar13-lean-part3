module

public import FiniteTopologyR865ElevenRoofThreeOriginalPadding00Data

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualUncoveredThreeRoofMaximalOrdinaryThreePadding00

open Topology ThirteenExceptionalTenCoreMarkCheck
set_option maxRecDepth 120000
set_option maxHeartbeats 0

theorem originalPaddingRows120To128 :
    (rows1.extract 120 128).all (fun row =>
      orderCheck 12 row && markedCutCheck 12 markedRows row) = true := by
  rw [← Array.all_toList]
  decide +kernel

#print axioms originalPaddingRows120To128

end FiniteTopology.ThirteenElevenActualUncoveredThreeRoofMaximalOrdinaryThreePadding00
