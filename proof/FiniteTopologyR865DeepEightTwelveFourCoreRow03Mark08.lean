module

public import FiniteTopologyR865DeepEightTwelveFourCoreCheck
public meta import Mathlib.Tactic.FinCases

@[expose] public section

namespace FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight

open Topology ThirteenNoBeatLayout.OneBeatCore WeakDeletionAddFiveTargetFloor WeakTwoBlockDrop

set_option maxHeartbeats 0
set_option maxRecDepth 55000

def descriptors03At08 : List DownUpDescriptor := descriptorsAt [4088, 4088, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0] (8 : Fin 12)

private theorem slice00 :
    ((descriptors03At08.drop (12 * 0)).take 12).all (anchoredFloorFiveCheck [4088, 4088, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0] 8) = true := by
  decide +kernel

private theorem slice01 :
    ((descriptors03At08.drop (12 * 1)).take 12).all (anchoredFloorFiveCheck [4088, 4088, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0] 8) = true := by
  decide +kernel

theorem fixed_floor_03_08 :
    descriptors03At08.all (anchoredFloorFiveCheck [4088, 4088, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0] 8) = true := by
  apply all_of_fixed_anchor_slices descriptors03At08 (anchoredFloorFiveCheck [4088, 4088, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0] 8)
    12 2 (by decide +kernel)
  intro i
  fin_cases i
  · exact slice00
  · exact slice01

#print axioms fixed_floor_03_08

end FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight
