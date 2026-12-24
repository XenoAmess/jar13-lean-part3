module

public import FiniteTopologyR865DeepEightTwelveFourCoreRow01Mark00
public import FiniteTopologyR865DeepEightTwelveFourCoreRow01Mark01
public import FiniteTopologyR865DeepEightTwelveFourCoreRow01Mark02
public import FiniteTopologyR865DeepEightTwelveFourCoreRow01Mark03
public import FiniteTopologyR865DeepEightTwelveFourCoreRow01Mark04
public import FiniteTopologyR865DeepEightTwelveFourCoreRow01Mark05
public import FiniteTopologyR865DeepEightTwelveFourCoreRow01Mark06
public import FiniteTopologyR865DeepEightTwelveFourCoreRow01Mark07
public import FiniteTopologyR865DeepEightTwelveFourCoreRow01Mark08
public import FiniteTopologyR865DeepEightTwelveFourCoreRow01Mark09
public import FiniteTopologyR865DeepEightTwelveFourCoreRow01Mark10
public import FiniteTopologyR865DeepEightTwelveFourCoreRow01Mark11
public meta import Mathlib.Tactic.FinCases

@[expose] public section

namespace FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight

open Topology ThirteenNoBeatLayout.OneBeatCore WeakDeletionAddFiveTargetFloor WeakTwoBlockDrop

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem fixed_core_01_all_marks
    (mark : Fin 12) :
    (descriptorsAt [4088, 4072, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0] mark).all (anchoredFloorFiveCheck [4088, 4072, 4080, 3584, 0, 0, 0, 0, 0, 0, 0, 0] mark) = true := by
  fin_cases mark
  · exact fixed_floor_01_00
  · exact fixed_floor_01_01
  · exact fixed_floor_01_02
  · exact fixed_floor_01_03
  · exact fixed_floor_01_04
  · exact fixed_floor_01_05
  · exact fixed_floor_01_06
  · exact fixed_floor_01_07
  · exact fixed_floor_01_08
  · exact fixed_floor_01_09
  · exact fixed_floor_01_10
  · exact fixed_floor_01_11

#print axioms fixed_core_01_all_marks

end FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight
