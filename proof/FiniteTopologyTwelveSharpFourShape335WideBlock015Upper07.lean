module

public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper07SuffixPart00
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper07SuffixPart01
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper07SuffixPart02
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper07SuffixPart03
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper07SuffixPart04
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper07SuffixPart05

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem filter_07 : scanMasks options 4 7 (fun tail => leaf (7 :: tail)) = true := by
  unfold scanMasks
  apply List.all_eq_true.mpr
  intro second eligible
  have splitOptions : (options.filter fun s => decide (7 ≤ s)) = [7, 15, 23, 27, 31, 39, 43, 47, 51, 55, 59, 63] := by decide +kernel
  rw [splitOptions] at eligible
  simp only [List.mem_cons, List.not_mem_nil, or_false] at eligible
  rcases eligible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact filter_07_07
  · exact filter_07_15
  · exact filter_07_23
  · exact filter_07_27
  · exact filter_07_31
  · exact filter_07_39
  · exact filter_07_43
  · exact filter_07_47
  · exact filter_07_51
  · exact filter_07_55
  · exact filter_07_59
  · exact filter_07_63

#print axioms filter_07

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015
