module

public import FiniteTopologyTwelveSharpFourShape335WideBlock015Data

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem filter_07_23 : scanMasks options 3 23
    (fun tail => leaf (7 :: 23 :: tail)) = true := by
  decide +kernel

#print axioms filter_07_23

theorem filter_07_27 : scanMasks options 3 27
    (fun tail => leaf (7 :: 27 :: tail)) = true := by
  decide +kernel

#print axioms filter_07_27

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015
