module

public import FiniteTopologyTwelveSharpFourShape335WideBlock015Data

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem filter_05_51 : scanMasks options 3 51
    (fun tail => leaf (5 :: 51 :: tail)) = true := by
  decide +kernel

#print axioms filter_05_51

theorem filter_05_55 : scanMasks options 3 55
    (fun tail => leaf (5 :: 55 :: tail)) = true := by
  decide +kernel

#print axioms filter_05_55

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015
