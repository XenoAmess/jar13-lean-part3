module

public import FiniteTopologyTwelveSharpFourShape335WideBlock015Data

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem filter_07_31 : scanMasks options 3 31
    (fun tail => leaf (7 :: 31 :: tail)) = true := by
  decide +kernel

#print axioms filter_07_31

theorem filter_07_39 : scanMasks options 3 39
    (fun tail => leaf (7 :: 39 :: tail)) = true := by
  decide +kernel

#print axioms filter_07_39

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015
