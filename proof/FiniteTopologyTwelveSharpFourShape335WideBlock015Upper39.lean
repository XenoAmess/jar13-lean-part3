module

public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper39Small00
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper39Small01

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem filter_39 : scanMasks options 4 39
    (fun tail => leaf (39 :: tail)) = true := by
  unfold scanMasks
  apply List.all_eq_true.mpr
  intro nextMask eligible
  have choices : (options.filter fun s => decide (39 ≤ s)) = [39, 43, 47, 51, 55, 59, 63] := by decide +kernel
  rw [choices] at eligible
  simp only [List.mem_cons, List.not_mem_nil, or_false] at eligible
  rcases eligible with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact filter_39_39
  · exact filter_39_43
  · exact filter_39_47
  · exact filter_39_51
  · exact filter_39_55
  · exact filter_39_59
  · exact filter_39_63

#print axioms filter_39

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015
