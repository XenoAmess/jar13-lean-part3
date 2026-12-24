module

public import FiniteTopologyR865ElevenRoofFourOriginalPadding28Data

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreePadding28

open Topology ThirteenExceptionalTenCoreMarkCheck
set_option maxRecDepth 120000
set_option maxHeartbeats 0

theorem originalPaddingRows288To296 :
    (rows1.extract 288 296).all (fun row =>
      orderCheck 12 row && markedCutCheck 12 markedRows row) = true := by
  rw [← Array.all_toList]
  decide +kernel

#print axioms originalPaddingRows288To296

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreePadding28
