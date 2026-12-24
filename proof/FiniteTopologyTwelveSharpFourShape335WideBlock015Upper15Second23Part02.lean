module

public import FiniteTopologyTwelveSharpFourShape335WideBlock015Data

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem filter_15_23_43 : scanMasks options 2 43
    (fun tail => leaf (15 :: 23 :: 43 :: tail)) = true := by
  decide +kernel

#print axioms filter_15_23_43

theorem filter_15_23_47 : scanMasks options 2 47
    (fun tail => leaf (15 :: 23 :: 47 :: tail)) = true := by
  decide +kernel

#print axioms filter_15_23_47

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015
