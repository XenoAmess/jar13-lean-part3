module

public import FiniteTopologyR865DeepEightTwelveFourCoreRow02Mark00
public import FiniteTopologyR865DeepEightTwelveFourCoreRow02Mark01
public import FiniteTopologyR865DeepEightTwelveFourCoreRow02Mark02
public import FiniteTopologyR865DeepEightTwelveFourCoreRow02Mark03
public import FiniteTopologyR865DeepEightTwelveFourCoreRow02Mark04
public import FiniteTopologyR865DeepEightTwelveFourCoreRow02Mark05
public import FiniteTopologyR865DeepEightTwelveFourCoreRow02Mark06
public import FiniteTopologyR865DeepEightTwelveFourCoreRow02Mark07
public import FiniteTopologyR865DeepEightTwelveFourCoreRow02Mark08
public import FiniteTopologyR865DeepEightTwelveFourCoreRow02Mark09
public import FiniteTopologyR865DeepEightTwelveFourCoreRow02Mark10
public import FiniteTopologyR865DeepEightTwelveFourCoreRow02Mark11
public meta import Mathlib.Tactic.FinCases

@[expose] public section

namespace FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight

open Topology ThirteenNoBeatLayout.OneBeatCore WeakDeletionAddFiveTargetFloor WeakTwoBlockDrop

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem fixed_core_02_all_marks
    (mark : Fin 12) :
    (descriptorsAt [4088, 4088, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0] mark).all (anchoredFloorFiveCheck [4088, 4088, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0] mark) = true := by
  fin_cases mark
  · exact fixed_floor_02_00
  · exact fixed_floor_02_01
  · exact fixed_floor_02_02
  · exact fixed_floor_02_03
  · exact fixed_floor_02_04
  · exact fixed_floor_02_05
  · exact fixed_floor_02_06
  · exact fixed_floor_02_07
  · exact fixed_floor_02_08
  · exact fixed_floor_02_09
  · exact fixed_floor_02_10
  · exact fixed_floor_02_11

#print axioms fixed_core_02_all_marks

end FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight
