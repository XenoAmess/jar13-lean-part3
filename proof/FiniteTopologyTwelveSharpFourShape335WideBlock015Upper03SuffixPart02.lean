module

public import FiniteTopologyTwelveSharpFourShape335WideBlock015Data

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem filter_03_15 : scanMasks options 3 15
    (fun tail => leaf (3 :: 15 :: tail)) = true := by
  decide +kernel

#print axioms filter_03_15

theorem filter_03_23 : scanMasks options 3 23
    (fun tail => leaf (3 :: 23 :: tail)) = true := by
  decide +kernel

#print axioms filter_03_23

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015
