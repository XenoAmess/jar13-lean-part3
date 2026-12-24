module

public import FiniteTopologyTwelveSharpFourShape335WideBlock014Upper23SuffixPart00
public import FiniteTopologyTwelveSharpFourShape335WideBlock014Upper23SuffixPart01
public import FiniteTopologyTwelveSharpFourShape335WideBlock014Upper23SuffixPart02
public import FiniteTopologyTwelveSharpFourShape335WideBlock014Upper23SuffixPart03

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock014

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem filter_23 : scanMasks options 4 23 (fun tail => leaf (23 :: tail)) = true := by
  unfold scanMasks
  apply List.all_eq_true.mpr
  intro second eligible
  have splitOptions : (options.filter fun s => decide (23 ≤ s)) = [23, 27, 31, 39, 47, 55, 63] := by decide +kernel
  rw [splitOptions] at eligible
  simp only [List.mem_cons, List.not_mem_nil, or_false] at eligible
  rcases eligible with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact filter_23_23
  · exact filter_23_27
  · exact filter_23_31
  · exact filter_23_39
  · exact filter_23_47
  · exact filter_23_55
  · exact filter_23_63

#print axioms filter_23

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock014
