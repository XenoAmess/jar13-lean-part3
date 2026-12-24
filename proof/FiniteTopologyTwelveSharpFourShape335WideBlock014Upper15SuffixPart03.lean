module

public import FiniteTopologyTwelveSharpFourShape335WideBlock014Data

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock014

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem filter_15_55 : scanMasks options 3 55
    (fun tail => leaf (15 :: 55 :: tail)) = true := by
  decide +kernel

#print axioms filter_15_55

theorem filter_15_63 : scanMasks options 3 63
    (fun tail => leaf (15 :: 63 :: tail)) = true := by
  decide +kernel

#print axioms filter_15_63

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock014
