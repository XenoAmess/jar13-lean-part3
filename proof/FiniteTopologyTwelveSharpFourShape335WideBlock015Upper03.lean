module

public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper03SuffixPart00
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper03SuffixPart01
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper03SuffixPart02
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper03SuffixPart03
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper03SuffixPart04
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper03SuffixPart05
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper03SuffixPart06
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper03SuffixPart07

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem filter_03 : scanMasks options 4 3 (fun tail => leaf (3 :: tail)) = true := by
  unfold scanMasks
  apply List.all_eq_true.mpr
  intro second eligible
  have splitOptions : (options.filter fun s => decide (3 ≤ s)) = [3, 5, 6, 7, 15, 23, 27, 31, 39, 43, 47, 51, 55, 59, 63] := by decide +kernel
  rw [splitOptions] at eligible
  simp only [List.mem_cons, List.not_mem_nil, or_false] at eligible
  rcases eligible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact filter_03_03
  · exact filter_03_05
  · exact filter_03_06
  · exact filter_03_07
  · exact filter_03_15
  · exact filter_03_23
  · exact filter_03_27
  · exact filter_03_31
  · exact filter_03_39
  · exact filter_03_43
  · exact filter_03_47
  · exact filter_03_51
  · exact filter_03_55
  · exact filter_03_59
  · exact filter_03_63

#print axioms filter_03

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015
