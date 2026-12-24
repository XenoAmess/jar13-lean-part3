module

public import FiniteTopologyTwelveSharpFourShape335WideBlock015Data

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem filter_15_23_51 : scanMasks options 2 51
    (fun tail => leaf (15 :: 23 :: 51 :: tail)) = true := by
  decide +kernel

#print axioms filter_15_23_51

theorem filter_15_23_55 : scanMasks options 2 55
    (fun tail => leaf (15 :: 23 :: 55 :: tail)) = true := by
  decide +kernel

#print axioms filter_15_23_55

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015
