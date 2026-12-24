module

public import FiniteTopologyR865ElevenRoofFourOriginalPadding24Data

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreePadding24

open Topology ThirteenExceptionalTenCoreMarkCheck
set_option maxRecDepth 120000
set_option maxHeartbeats 0

theorem originalPaddingRows176To184 :
    (rows1.extract 176 184).all (fun row =>
      orderCheck 12 row && markedCutCheck 12 markedRows row) = true := by
  rw [← Array.all_toList]
  decide +kernel

#print axioms originalPaddingRows176To184

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreePadding24
