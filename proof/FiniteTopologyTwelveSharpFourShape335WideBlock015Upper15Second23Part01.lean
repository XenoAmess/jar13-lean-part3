module

public import FiniteTopologyTwelveSharpFourShape335WideBlock015Data

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem filter_15_23_31 : scanMasks options 2 31
    (fun tail => leaf (15 :: 23 :: 31 :: tail)) = true := by
  decide +kernel

#print axioms filter_15_23_31

theorem filter_15_23_39 : scanMasks options 2 39
    (fun tail => leaf (15 :: 23 :: 39 :: tail)) = true := by
  decide +kernel

#print axioms filter_15_23_39

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015
