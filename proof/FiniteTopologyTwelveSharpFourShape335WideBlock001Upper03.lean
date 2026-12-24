module

public import FiniteTopologyTwelveSharpFourShape335WideBlock001Data

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue.Shape335WideBlock001

set_option maxRecDepth 35000
set_option maxHeartbeats 0

theorem filter_03 : scanMasks options 4 3 (fun tail => leaf (3 :: tail)) = true := by
  decide +kernel

#print axioms filter_03

end FiniteTopology.SortedLayerCatalogue.Shape335WideBlock001
