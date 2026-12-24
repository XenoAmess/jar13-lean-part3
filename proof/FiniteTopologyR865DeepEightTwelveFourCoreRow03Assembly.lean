module

public import FiniteTopologyR865DeepEightTwelveFourCoreRow03Mark00
public import FiniteTopologyR865DeepEightTwelveFourCoreRow03Mark01
public import FiniteTopologyR865DeepEightTwelveFourCoreRow03Mark02
public import FiniteTopologyR865DeepEightTwelveFourCoreRow03Mark03
public import FiniteTopologyR865DeepEightTwelveFourCoreRow03Mark04
public import FiniteTopologyR865DeepEightTwelveFourCoreRow03Mark05
public import FiniteTopologyR865DeepEightTwelveFourCoreRow03Mark06
public import FiniteTopologyR865DeepEightTwelveFourCoreRow03Mark07
public import FiniteTopologyR865DeepEightTwelveFourCoreRow03Mark08
public import FiniteTopologyR865DeepEightTwelveFourCoreRow03Mark09
public import FiniteTopologyR865DeepEightTwelveFourCoreRow03Mark10
public import FiniteTopologyR865DeepEightTwelveFourCoreRow03Mark11
public meta import Mathlib.Tactic.FinCases

@[expose] public section

namespace FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight

open Topology ThirteenNoBeatLayout.OneBeatCore WeakDeletionAddFiveTargetFloor WeakTwoBlockDrop

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem fixed_core_03_all_marks
    (mark : Fin 12) :
    (descriptorsAt [4088, 4088, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0] mark).all (anchoredFloorFiveCheck [4088, 4088, 4080, 3840, 0, 0, 0, 0, 0, 0, 0, 0] mark) = true := by
  fin_cases mark
  · exact fixed_floor_03_00
  · exact fixed_floor_03_01
  · exact fixed_floor_03_02
  · exact fixed_floor_03_03
  · exact fixed_floor_03_04
  · exact fixed_floor_03_05
  · exact fixed_floor_03_06
  · exact fixed_floor_03_07
  · exact fixed_floor_03_08
  · exact fixed_floor_03_09
  · exact fixed_floor_03_10
  · exact fixed_floor_03_11

#print axioms fixed_core_03_all_marks

end FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight
