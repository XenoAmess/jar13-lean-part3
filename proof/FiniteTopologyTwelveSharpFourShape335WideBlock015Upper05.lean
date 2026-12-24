module

public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper05SuffixPart00
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper05SuffixPart01
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper05SuffixPart02
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper05SuffixPart03
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper05SuffixPart04
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper05SuffixPart05
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper05SuffixPart06

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem filter_05 : scanMasks options 4 5 (fun tail => leaf (5 :: tail)) = true := by
  unfold scanMasks
  apply List.all_eq_true.mpr
  intro second eligible
  have splitOptions : (options.filter fun s => decide (5 ≤ s)) = [5, 6, 7, 15, 23, 27, 31, 39, 43, 47, 51, 55, 59, 63] := by decide +kernel
  rw [splitOptions] at eligible
  simp only [List.mem_cons, List.not_mem_nil, or_false] at eligible
  rcases eligible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact filter_05_05
  · exact filter_05_06
  · exact filter_05_07
  · exact filter_05_15
  · exact filter_05_23
  · exact filter_05_27
  · exact filter_05_31
  · exact filter_05_39
  · exact filter_05_43
  · exact filter_05_47
  · exact filter_05_51
  · exact filter_05_55
  · exact filter_05_59
  · exact filter_05_63

#print axioms filter_05

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015
