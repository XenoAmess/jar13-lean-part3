module

public import FiniteTopologyTwelveSharpFourShape335WideBlock015Data

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem filter_03_63 : scanMasks options 3 63
    (fun tail => leaf (3 :: 63 :: tail)) = true := by
  decide +kernel

#print axioms filter_03_63

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015
