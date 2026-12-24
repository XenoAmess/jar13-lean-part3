module

public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper15SuffixPart00
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper15SuffixPart01
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper15SuffixPart02
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper15SuffixPart03
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper15SuffixPart04
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper15SuffixPart05

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem filter_15 : scanMasks options 4 15 (fun tail => leaf (15 :: tail)) = true := by
  unfold scanMasks
  apply List.all_eq_true.mpr
  intro second eligible
  have splitOptions : (options.filter fun s => decide (15 ≤ s)) = [15, 23, 27, 31, 39, 43, 47, 51, 55, 59, 63] := by decide +kernel
  rw [splitOptions] at eligible
  simp only [List.mem_cons, List.not_mem_nil, or_false] at eligible
  rcases eligible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact filter_15_15
  · exact filter_15_23
  · exact filter_15_27
  · exact filter_15_31
  · exact filter_15_39
  · exact filter_15_43
  · exact filter_15_47
  · exact filter_15_51
  · exact filter_15_55
  · exact filter_15_59
  · exact filter_15_63

#print axioms filter_15

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015
