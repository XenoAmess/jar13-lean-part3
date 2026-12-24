module

public import FiniteTopologyR865ElevenRoofFourOriginalPadding04Data

@[expose] public section

namespace FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreePadding04

open Topology ThirteenExceptionalTenCoreMarkCheck
set_option maxRecDepth 120000
set_option maxHeartbeats 0

theorem originalPaddingRows264To268 :
    (rows1.extract 264 268).all (fun row =>
      orderCheck 12 row && markedCutCheck 12 markedRows row) = true := by
  rw [← Array.all_toList]
  decide +kernel

#print axioms originalPaddingRows264To268

end FiniteTopology.ThirteenElevenActualRoof4MaximalOrdinaryThreePadding04
