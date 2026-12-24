module

public import FiniteTopologyTwelveSharpFourShape335WideBlock015Data

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem filter_03_55 : scanMasks options 3 55
    (fun tail => leaf (3 :: 55 :: tail)) = true := by
  decide +kernel

#print axioms filter_03_55

theorem filter_03_59 : scanMasks options 3 59
    (fun tail => leaf (3 :: 59 :: tail)) = true := by
  decide +kernel

#print axioms filter_03_59

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015
