module

public import FiniteTopologyTwelveSharpFourShape335WideBlock015Data

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem filter_06_06 : scanMasks options 3 6
    (fun tail => leaf (6 :: 6 :: tail)) = true := by
  decide +kernel

#print axioms filter_06_06

theorem filter_06_07 : scanMasks options 3 7
    (fun tail => leaf (6 :: 7 :: tail)) = true := by
  decide +kernel

#print axioms filter_06_07

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015
