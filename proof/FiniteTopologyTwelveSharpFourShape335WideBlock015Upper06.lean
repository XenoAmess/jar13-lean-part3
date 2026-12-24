module

public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper06SuffixPart00
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper06SuffixPart01
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper06SuffixPart02
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper06SuffixPart03
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper06SuffixPart04
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper06SuffixPart05
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper06SuffixPart06

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem filter_06 : scanMasks options 4 6 (fun tail => leaf (6 :: tail)) = true := by
  unfold scanMasks
  apply List.all_eq_true.mpr
  intro second eligible
  have splitOptions : (options.filter fun s => decide (6 ≤ s)) = [6, 7, 15, 23, 27, 31, 39, 43, 47, 51, 55, 59, 63] := by decide +kernel
  rw [splitOptions] at eligible
  simp only [List.mem_cons, List.not_mem_nil, or_false] at eligible
  rcases eligible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact filter_06_06
  · exact filter_06_07
  · exact filter_06_15
  · exact filter_06_23
  · exact filter_06_27
  · exact filter_06_31
  · exact filter_06_39
  · exact filter_06_43
  · exact filter_06_47
  · exact filter_06_51
  · exact filter_06_55
  · exact filter_06_59
  · exact filter_06_63

#print axioms filter_06

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015
