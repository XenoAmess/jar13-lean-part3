module

public import FiniteTopologyR865DeepEightTwelveFourCoreCheck
public meta import Mathlib.Tactic.FinCases

@[expose] public section

namespace FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight

open Topology ThirteenNoBeatLayout.OneBeatCore WeakDeletionAddFiveTargetFloor WeakTwoBlockDrop

set_option maxHeartbeats 0
set_option maxRecDepth 55000

def descriptors00At02 : List DownUpDescriptor := descriptorsAt [4088, 4088, 4064, 3584, 0, 0, 0, 0, 0, 0, 0, 0] (2 : Fin 12)

private theorem slice00 :
    ((descriptors00At02.drop (12 * 0)).take 12).all (anchoredFloorFiveCheck [4088, 4088, 4064, 3584, 0, 0, 0, 0, 0, 0, 0, 0] 2) = true := by
  decide +kernel

private theorem slice01 :
    ((descriptors00At02.drop (12 * 1)).take 12).all (anchoredFloorFiveCheck [4088, 4088, 4064, 3584, 0, 0, 0, 0, 0, 0, 0, 0] 2) = true := by
  decide +kernel

private theorem slice02 :
    ((descriptors00At02.drop (12 * 2)).take 12).all (anchoredFloorFiveCheck [4088, 4088, 4064, 3584, 0, 0, 0, 0, 0, 0, 0, 0] 2) = true := by
  decide +kernel

private theorem slice03 :
    ((descriptors00At02.drop (12 * 3)).take 12).all (anchoredFloorFiveCheck [4088, 4088, 4064, 3584, 0, 0, 0, 0, 0, 0, 0, 0] 2) = true := by
  decide +kernel

private theorem slice04 :
    ((descriptors00At02.drop (12 * 4)).take 12).all (anchoredFloorFiveCheck [4088, 4088, 4064, 3584, 0, 0, 0, 0, 0, 0, 0, 0] 2) = true := by
  decide +kernel

private theorem slice05 :
    ((descriptors00At02.drop (12 * 5)).take 12).all (anchoredFloorFiveCheck [4088, 4088, 4064, 3584, 0, 0, 0, 0, 0, 0, 0, 0] 2) = true := by
  decide +kernel

private theorem slice06 :
    ((descriptors00At02.drop (12 * 6)).take 12).all (anchoredFloorFiveCheck [4088, 4088, 4064, 3584, 0, 0, 0, 0, 0, 0, 0, 0] 2) = true := by
  decide +kernel

private theorem slice07 :
    ((descriptors00At02.drop (12 * 7)).take 12).all (anchoredFloorFiveCheck [4088, 4088, 4064, 3584, 0, 0, 0, 0, 0, 0, 0, 0] 2) = true := by
  decide +kernel

private theorem slice08 :
    ((descriptors00At02.drop (12 * 8)).take 12).all (anchoredFloorFiveCheck [4088, 4088, 4064, 3584, 0, 0, 0, 0, 0, 0, 0, 0] 2) = true := by
  decide +kernel

private theorem slice09 :
    ((descriptors00At02.drop (12 * 9)).take 12).all (anchoredFloorFiveCheck [4088, 4088, 4064, 3584, 0, 0, 0, 0, 0, 0, 0, 0] 2) = true := by
  decide +kernel

private theorem slice10 :
    ((descriptors00At02.drop (12 * 10)).take 12).all (anchoredFloorFiveCheck [4088, 4088, 4064, 3584, 0, 0, 0, 0, 0, 0, 0, 0] 2) = true := by
  decide +kernel

theorem fixed_floor_00_02 :
    descriptors00At02.all (anchoredFloorFiveCheck [4088, 4088, 4064, 3584, 0, 0, 0, 0, 0, 0, 0, 0] 2) = true := by
  apply all_of_fixed_anchor_slices descriptors00At02 (anchoredFloorFiveCheck [4088, 4088, 4064, 3584, 0, 0, 0, 0, 0, 0, 0, 0] 2)
    12 11 (by decide +kernel)
  intro i
  fin_cases i
  · exact slice00
  · exact slice01
  · exact slice02
  · exact slice03
  · exact slice04
  · exact slice05
  · exact slice06
  · exact slice07
  · exact slice08
  · exact slice09
  · exact slice10

#print axioms fixed_floor_00_02

end FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight
