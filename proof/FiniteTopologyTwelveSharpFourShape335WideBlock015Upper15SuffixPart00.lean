module

public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper15Second15Part00
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper15Second15Part01
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper15Second15Part02
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper15Second15Part03
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper15Second15Part04
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper15Second15Part05
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper15Second23Part00
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper15Second23Part01
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper15Second23Part02
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper15Second23Part03
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper15Second23Part04

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem filter_15_15 : scanMasks options 3 15
    (fun tail => leaf (15 :: 15 :: tail)) = true := by
  unfold scanMasks
  apply List.all_eq_true.mpr
  intro third eligible
  have choices : (options.filter fun s => decide (15 ≤ s)) = [15, 23, 27, 31, 39, 43, 47, 51, 55, 59, 63] := by decide +kernel
  rw [choices] at eligible
  simp only [List.mem_cons, List.not_mem_nil, or_false] at eligible
  rcases eligible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact filter_15_15_15
  · exact filter_15_15_23
  · exact filter_15_15_27
  · exact filter_15_15_31
  · exact filter_15_15_39
  · exact filter_15_15_43
  · exact filter_15_15_47
  · exact filter_15_15_51
  · exact filter_15_15_55
  · exact filter_15_15_59
  · exact filter_15_15_63

#print axioms filter_15_15

theorem filter_15_23 : scanMasks options 3 23
    (fun tail => leaf (15 :: 23 :: tail)) = true := by
  unfold scanMasks
  apply List.all_eq_true.mpr
  intro third eligible
  have choices : (options.filter fun s => decide (23 ≤ s)) = [23, 27, 31, 39, 43, 47, 51, 55, 59, 63] := by decide +kernel
  rw [choices] at eligible
  simp only [List.mem_cons, List.not_mem_nil, or_false] at eligible
  rcases eligible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact filter_15_23_23
  · exact filter_15_23_27
  · exact filter_15_23_31
  · exact filter_15_23_39
  · exact filter_15_23_43
  · exact filter_15_23_47
  · exact filter_15_23_51
  · exact filter_15_23_55
  · exact filter_15_23_59
  · exact filter_15_23_63

#print axioms filter_15_23

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015
