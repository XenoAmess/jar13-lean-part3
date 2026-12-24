module

public import FiniteTopologyTwelveSharpFourShape335WideBlock014Upper39SuffixPart00
public import FiniteTopologyTwelveSharpFourShape335WideBlock014Upper39SuffixPart01

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock014

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem filter_39 : scanMasks options 4 39 (fun tail => leaf (39 :: tail)) = true := by
  unfold scanMasks
  apply List.all_eq_true.mpr
  intro second eligible
  have splitOptions : (options.filter fun s => decide (39 ≤ s)) = [39, 47, 55, 63] := by decide +kernel
  rw [splitOptions] at eligible
  simp only [List.mem_cons, List.not_mem_nil, or_false] at eligible
  rcases eligible with rfl | rfl | rfl | rfl
  · exact filter_39_39
  · exact filter_39_47
  · exact filter_39_55
  · exact filter_39_63

#print axioms filter_39

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock014
