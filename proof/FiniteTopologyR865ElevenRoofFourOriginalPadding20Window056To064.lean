module

public import FiniteTopologyR865ElevenRoofFourOriginalPadding20Data

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreePadding20

open Topology ThirteenExceptionalTenCoreMarkCheck
set_option maxRecDepth 120000
set_option maxHeartbeats 0

theorem originalPaddingRows056To064 :
    (rows1.extract 56 64).all (fun row =>
      orderCheck 12 row && markedCutCheck 12 markedRows row) = true := by
  rw [← Array.all_toList]
  decide +kernel

#print axioms originalPaddingRows056To064

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreePadding20
