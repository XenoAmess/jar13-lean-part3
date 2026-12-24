module

public import FiniteTopologyR865ElevenRoofFourOriginalPadding08Data

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreePadding08

open Topology ThirteenExceptionalTenCoreMarkCheck
set_option maxRecDepth 120000
set_option maxHeartbeats 0

theorem originalPaddingRows288To293 :
    (rows1.extract 288 293).all (fun row =>
      orderCheck 12 row && markedCutCheck 12 markedRows row) = true := by
  rw [← Array.all_toList]
  decide +kernel

#print axioms originalPaddingRows288To293

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreePadding08
