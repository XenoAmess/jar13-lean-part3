module

public import FiniteTopologyTwelveSharpFourShape335WideBlock014Upper31SuffixPart00
public import FiniteTopologyTwelveSharpFourShape335WideBlock014Upper31SuffixPart01
public import FiniteTopologyTwelveSharpFourShape335WideBlock014Upper31SuffixPart02

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock014

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem filter_31 : scanMasks options 4 31 (fun tail => leaf (31 :: tail)) = true := by
  unfold scanMasks
  apply List.all_eq_true.mpr
  intro second eligible
  have splitOptions : (options.filter fun s => decide (31 ≤ s)) = [31, 39, 47, 55, 63] := by decide +kernel
  rw [splitOptions] at eligible
  simp only [List.mem_cons, List.not_mem_nil, or_false] at eligible
  rcases eligible with rfl | rfl | rfl | rfl | rfl
  · exact filter_31_31
  · exact filter_31_39
  · exact filter_31_47
  · exact filter_31_55
  · exact filter_31_63

#print axioms filter_31

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock014
