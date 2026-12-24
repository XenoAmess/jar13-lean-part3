module

public import FiniteTopologyR865ElevenRoofFourOriginalPadding12Data

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreePadding12

open Topology ThirteenExceptionalTenCoreMarkCheck
set_option maxRecDepth 120000
set_option maxHeartbeats 0

theorem originalPaddingRows248To256 :
    (rows1.extract 248 256).all (fun row =>
      orderCheck 12 row && markedCutCheck 12 markedRows row) = true := by
  rw [← Array.all_toList]
  decide +kernel

#print axioms originalPaddingRows248To256

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreePadding12
