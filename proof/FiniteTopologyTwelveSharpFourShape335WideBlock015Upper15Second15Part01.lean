module

public import FiniteTopologyTwelveSharpFourShape335WideBlock015Data

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem filter_15_15_27 : scanMasks options 2 27
    (fun tail => leaf (15 :: 15 :: 27 :: tail)) = true := by
  decide +kernel

#print axioms filter_15_15_27

theorem filter_15_15_31 : scanMasks options 2 31
    (fun tail => leaf (15 :: 15 :: 31 :: tail)) = true := by
  decide +kernel

#print axioms filter_15_15_31

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015
