module

public import FiniteTopologyR865DeepEightTwelveFourCoreRow00Mark00
public import FiniteTopologyR865DeepEightTwelveFourCoreRow00Mark01
public import FiniteTopologyR865DeepEightTwelveFourCoreRow00Mark02
public import FiniteTopologyR865DeepEightTwelveFourCoreRow00Mark03
public import FiniteTopologyR865DeepEightTwelveFourCoreRow00Mark04
public import FiniteTopologyR865DeepEightTwelveFourCoreRow00Mark05
public import FiniteTopologyR865DeepEightTwelveFourCoreRow00Mark06
public import FiniteTopologyR865DeepEightTwelveFourCoreRow00Mark07
public import FiniteTopologyR865DeepEightTwelveFourCoreRow00Mark08
public import FiniteTopologyR865DeepEightTwelveFourCoreRow00Mark09
public import FiniteTopologyR865DeepEightTwelveFourCoreRow00Mark10
public import FiniteTopologyR865DeepEightTwelveFourCoreRow00Mark11
public meta import Mathlib.Tactic.FinCases

@[expose] public section

namespace FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight

open Topology ThirteenNoBeatLayout.OneBeatCore WeakDeletionAddFiveTargetFloor WeakTwoBlockDrop

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem fixed_core_00_all_marks
    (mark : Fin 12) :
    (descriptorsAt [4088, 4088, 4064, 3584, 0, 0, 0, 0, 0, 0, 0, 0] mark).all (anchoredFloorFiveCheck [4088, 4088, 4064, 3584, 0, 0, 0, 0, 0, 0, 0, 0] mark) = true := by
  fin_cases mark
  · exact fixed_floor_00_00
  · exact fixed_floor_00_01
  · exact fixed_floor_00_02
  · exact fixed_floor_00_03
  · exact fixed_floor_00_04
  · exact fixed_floor_00_05
  · exact fixed_floor_00_06
  · exact fixed_floor_00_07
  · exact fixed_floor_00_08
  · exact fixed_floor_00_09
  · exact fixed_floor_00_10
  · exact fixed_floor_00_11

#print axioms fixed_core_00_all_marks

end FiniteTopology.MarkedOrder.R865EndpointSpectrum.OrdinaryEight
