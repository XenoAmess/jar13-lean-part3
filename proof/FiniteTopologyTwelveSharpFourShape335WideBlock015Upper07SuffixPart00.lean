module

public import FiniteTopologyTwelveSharpFourShape335WideBlock015Data

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem filter_07_07 : scanMasks options 3 7
    (fun tail => leaf (7 :: 7 :: tail)) = true := by
  decide +kernel

#print axioms filter_07_07

theorem filter_07_15 : scanMasks options 3 15
    (fun tail => leaf (7 :: 15 :: tail)) = true := by
  decide +kernel

#print axioms filter_07_15

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015
