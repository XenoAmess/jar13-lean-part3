module

public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper31Small00
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper31Small01
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper31Small02

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem filter_31 : scanMasks options 4 31
    (fun tail => leaf (31 :: tail)) = true := by
  unfold scanMasks
  apply List.all_eq_true.mpr
  intro nextMask eligible
  have choices : (options.filter fun s => decide (31 ≤ s)) = [31, 39, 43, 47, 51, 55, 59, 63] := by decide +kernel
  rw [choices] at eligible
  simp only [List.mem_cons, List.not_mem_nil, or_false] at eligible
  rcases eligible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact filter_31_31
  · exact filter_31_39
  · exact filter_31_43
  · exact filter_31_47
  · exact filter_31_51
  · exact filter_31_55
  · exact filter_31_59
  · exact filter_31_63

#print axioms filter_31

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015
