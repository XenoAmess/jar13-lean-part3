module

public import FiniteTopologyTwelveSharpFourShape335WideBlock015Data

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem filter_31_39 : scanMasks options 3 39
    (fun tail => leaf (31 :: 39 :: tail)) = true := by
  decide +kernel

#print axioms filter_31_39

theorem filter_31_43 : scanMasks options 3 43
    (fun tail => leaf (31 :: 43 :: tail)) = true := by
  decide +kernel

#print axioms filter_31_43

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015
