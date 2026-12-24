module

public import FiniteTopologyTwelveSharpFourShape335WideBlock014Data

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock014

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem filter_31_31 : scanMasks options 3 31
    (fun tail => leaf (31 :: 31 :: tail)) = true := by
  decide +kernel

#print axioms filter_31_31

theorem filter_31_39 : scanMasks options 3 39
    (fun tail => leaf (31 :: 39 :: tail)) = true := by
  decide +kernel

#print axioms filter_31_39

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock014
