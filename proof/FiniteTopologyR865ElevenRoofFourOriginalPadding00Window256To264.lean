module

public import FiniteTopologyR865ElevenRoofFourOriginalPadding00Data

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreePadding00

open Topology ThirteenExceptionalTenCoreMarkCheck
set_option maxRecDepth 120000
set_option maxHeartbeats 0

theorem originalPaddingRows256To264 :
    (rows1.extract 256 264).all (fun row =>
      orderCheck 12 row && markedCutCheck 12 markedRows row) = true := by
  rw [← Array.all_toList]
  decide +kernel

#print axioms originalPaddingRows256To264

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreePadding00
