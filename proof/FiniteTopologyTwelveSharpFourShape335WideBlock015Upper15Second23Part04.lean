module

public import FiniteTopologyTwelveSharpFourShape335WideBlock015Data

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem filter_15_23_59 : scanMasks options 2 59
    (fun tail => leaf (15 :: 23 :: 59 :: tail)) = true := by
  decide +kernel

#print axioms filter_15_23_59

theorem filter_15_23_63 : scanMasks options 2 63
    (fun tail => leaf (15 :: 23 :: 63 :: tail)) = true := by
  decide +kernel

#print axioms filter_15_23_63

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015
