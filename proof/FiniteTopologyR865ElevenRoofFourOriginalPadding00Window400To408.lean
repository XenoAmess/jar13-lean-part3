module

public import FiniteTopologyR865ElevenRoofFourOriginalPadding00Data

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreePadding00

open Topology ThirteenExceptionalTenCoreMarkCheck
set_option maxRecDepth 120000
set_option maxHeartbeats 0

theorem originalPaddingRows400To408 :
    (rows1.extract 400 408).all (fun row =>
      orderCheck 12 row && markedCutCheck 12 markedRows row) = true := by
  rw [← Array.all_toList]
  decide +kernel

#print axioms originalPaddingRows400To408

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreePadding00
