module

public import FiniteTopologyR865ElevenRoofFourOriginalPadding20Data

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreePadding20

open Topology ThirteenExceptionalTenCoreMarkCheck
set_option maxRecDepth 120000
set_option maxHeartbeats 0

theorem originalPaddingRows184To188 :
    (rows1.extract 184 188).all (fun row =>
      orderCheck 12 row && markedCutCheck 12 markedRows row) = true := by
  rw [← Array.all_toList]
  decide +kernel

#print axioms originalPaddingRows184To188

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreePadding20
