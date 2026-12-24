module

public import FiniteTopologyTwelveSharpFourShape335WideBlock015Data

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem filter_06_27 : scanMasks options 3 27
    (fun tail => leaf (6 :: 27 :: tail)) = true := by
  decide +kernel

#print axioms filter_06_27

theorem filter_06_31 : scanMasks options 3 31
    (fun tail => leaf (6 :: 31 :: tail)) = true := by
  decide +kernel

#print axioms filter_06_31

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock015
