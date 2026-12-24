module

public import FiniteTopologyR865DeepEightTwelveFourCoreCheck
public meta import Mathlib.Tactic.FinCases

@[expose] public section

namespace FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight

open Topology ThirteenNoBeatLayout.OneBeatCore WeakDeletionAddFiveTargetFloor WeakTwoBlockDrop

set_option maxHeartbeats 0
set_option maxRecDepth 55000

def descriptors03At03 : List DownUpDescriptor := descriptorsAt [4088, 4088, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0] (3 : Fin 12)

private theorem slice00 :
    ((descriptors03At03.drop (12 * 0)).take 12).all (anchoredFloorFiveCheck [4088, 4088, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0] 3) = true := by
  decide +kernel

private theorem slice01 :
    ((descriptors03At03.drop (12 * 1)).take 12).all (anchoredFloorFiveCheck [4088, 4088, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0] 3) = true := by
  decide +kernel

theorem fixed_floor_03_03 :
    descriptors03At03.all (anchoredFloorFiveCheck [4088, 4088, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0] 3) = true := by
  apply all_of_fixed_anchor_slices descriptors03At03 (anchoredFloorFiveCheck [4088, 4088, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0] 3)
    12 2 (by decide +kernel)
  intro i
  fin_cases i
  · exact slice00
  · exact slice01

#print axioms fixed_floor_03_03

end FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight
