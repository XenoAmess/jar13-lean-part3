module

public import FiniteTopologyTwelveSharpFourShape335WideBlock015Data

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem filter_15_23_23 : scanMasks options 2 23
    (fun tail => leaf (15 :: 23 :: 23 :: tail)) = true := by
  decide +kernel

#print axioms filter_15_23_23

theorem filter_15_23_27 : scanMasks options 2 27
    (fun tail => leaf (15 :: 23 :: 27 :: tail)) = true := by
  decide +kernel

#print axioms filter_15_23_27

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015
