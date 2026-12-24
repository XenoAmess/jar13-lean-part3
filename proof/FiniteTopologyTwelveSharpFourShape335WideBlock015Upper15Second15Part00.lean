module

public import FiniteTopologyTwelveSharpFourShape335WideBlock015Data

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem filter_15_15_15 : scanMasks options 2 15
    (fun tail => leaf (15 :: 15 :: 15 :: tail)) = true := by
  decide +kernel

#print axioms filter_15_15_15

theorem filter_15_15_23 : scanMasks options 2 23
    (fun tail => leaf (15 :: 15 :: 23 :: tail)) = true := by
  decide +kernel

#print axioms filter_15_15_23

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015
