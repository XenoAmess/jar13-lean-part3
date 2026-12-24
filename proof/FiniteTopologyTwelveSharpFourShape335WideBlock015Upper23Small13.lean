module

public import FiniteTopologyTwelveSharpFourShape335WideBlock015Data

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem filter_23_39 : scanMasks options 3 39
    (fun tail => leaf (23 :: 39 :: tail)) = true := by
  decide +kernel

#print axioms filter_23_39

theorem filter_23_43 : scanMasks options 3 43
    (fun tail => leaf (23 :: 43 :: tail)) = true := by
  decide +kernel

#print axioms filter_23_43

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015
