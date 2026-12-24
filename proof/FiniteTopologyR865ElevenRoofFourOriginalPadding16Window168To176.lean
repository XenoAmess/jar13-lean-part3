module

public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Data

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreePadding16

open Topology ThirteenExceptionalTenCoreMarkCheck
set_option maxRecDepth 120000
set_option maxHeartbeats 0

theorem originalPaddingRows168To176 :
    (rows1.extract 168 176).all (fun row =>
      orderCheck 12 row && markedCutCheck 12 markedRows row) = true := by
  rw [← Array.all_toList]
  decide +kernel

#print axioms originalPaddingRows168To176

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreePadding16
