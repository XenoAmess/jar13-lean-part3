module

public import FiniteTopologyR865ElevenRoofFourOriginalPadding16Data

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreePadding16

open Topology ThirteenExceptionalTenCoreMarkCheck
set_option maxRecDepth 120000
set_option maxHeartbeats 0

theorem originalPaddingRows312To317 :
    (rows1.extract 312 317).all (fun row =>
      orderCheck 12 row && markedCutCheck 12 markedRows row) = true := by
  rw [← Array.all_toList]
  decide +kernel

#print axioms originalPaddingRows312To317

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreePadding16
