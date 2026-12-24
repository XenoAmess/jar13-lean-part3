module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice00

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem Slice00ParentChunk02_coverage :
    checkRegrowthRoster Slice00ParentChunk02 Slice00Routes = true := by
  decide +kernel

#print axioms Slice00ParentChunk02_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
