module

public import FiniteTopologyTwelveSharpFourShape335WideBlock015Data

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem filter_03_03 : scanMasks options 3 3
    (fun tail => leaf (3 :: 3 :: tail)) = true := by
  decide +kernel

#print axioms filter_03_03

theorem filter_03_05 : scanMasks options 3 5
    (fun tail => leaf (3 :: 5 :: tail)) = true := by
  decide +kernel

#print axioms filter_03_05

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015
