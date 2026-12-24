module

public import FiniteTopologyTwelveSharpFourShape335WideBlock014Data

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock014

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem filter_05_05 : scanMasks options 3 5
    (fun tail => leaf (5 :: 5 :: tail)) = true := by
  decide +kernel

#print axioms filter_05_05

theorem filter_05_06 : scanMasks options 3 6
    (fun tail => leaf (5 :: 6 :: tail)) = true := by
  decide +kernel

#print axioms filter_05_06

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock014
