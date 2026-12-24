module

public import FiniteTopologyR865ElevenRoofFourOriginalPadding24Data

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreePadding24

open Topology ThirteenExceptionalTenCoreMarkCheck
set_option maxRecDepth 120000
set_option maxHeartbeats 0

theorem originalPaddingRows184To192 :
    (rows1.extract 184 192).all (fun row =>
      orderCheck 12 row && markedCutCheck 12 markedRows row) = true := by
  rw [← Array.all_toList]
  decide +kernel

#print axioms originalPaddingRows184To192

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreePadding24
