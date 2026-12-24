module

public import FiniteTopologyTwelveSharpFourShape335WideBlock014Upper27SuffixPart00
public import FiniteTopologyTwelveSharpFourShape335WideBlock014Upper27SuffixPart01
public import FiniteTopologyTwelveSharpFourShape335WideBlock014Upper27SuffixPart02

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock014

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem filter_27 : scanMasks options 4 27 (fun tail => leaf (27 :: tail)) = true := by
  unfold scanMasks
  apply List.all_eq_true.mpr
  intro second eligible
  have splitOptions : (options.filter fun s => decide (27 ≤ s)) = [27, 31, 39, 47, 55, 63] := by decide +kernel
  rw [splitOptions] at eligible
  simp only [List.mem_cons, List.not_mem_nil, or_false] at eligible
  rcases eligible with rfl | rfl | rfl | rfl | rfl | rfl
  · exact filter_27_27
  · exact filter_27_31
  · exact filter_27_39
  · exact filter_27_47
  · exact filter_27_55
  · exact filter_27_63

#print axioms filter_27

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock014
