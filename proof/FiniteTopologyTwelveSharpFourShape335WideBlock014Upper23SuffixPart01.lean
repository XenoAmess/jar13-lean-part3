module

public import FiniteTopologyTwelveSharpFourShape335WideBlock014Data

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock014

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem filter_23_31 : scanMasks options 3 31
    (fun tail => leaf (23 :: 31 :: tail)) = true := by
  decide +kernel

#print axioms filter_23_31

theorem filter_23_39 : scanMasks options 3 39
    (fun tail => leaf (23 :: 39 :: tail)) = true := by
  decide +kernel

#print axioms filter_23_39

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock014
