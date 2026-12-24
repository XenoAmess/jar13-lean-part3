module

public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper23Second23Third23
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper23Second23Third27
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper23Second23Third31
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper23Second23Third39
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper23Second23Third43
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper23Second23Third47
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper23Second23Third51
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper23Second23Third55
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper23Second23Third59
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper23Second23Third63
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper23Second23
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper23Small11
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper23Small12
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper23Small13
public import FiniteTopologyTwelveSharpFourShape335WideBlock015Upper23Small14

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem filter_23 : scanMasks options 4 23
    (fun tail => leaf (23 :: tail)) = true := by
  unfold scanMasks
  apply List.all_eq_true.mpr
  intro nextMask eligible
  have choices : (options.filter fun s => decide (23 ≤ s)) = [23, 27, 31, 39, 43, 47, 51, 55, 59, 63] := by decide +kernel
  rw [choices] at eligible
  simp only [List.mem_cons, List.not_mem_nil, or_false] at eligible
  rcases eligible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact filter_23_23
  · exact filter_23_27
  · exact filter_23_31
  · exact filter_23_39
  · exact filter_23_43
  · exact filter_23_47
  · exact filter_23_51
  · exact filter_23_55
  · exact filter_23_59
  · exact filter_23_63

#print axioms filter_23

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015
