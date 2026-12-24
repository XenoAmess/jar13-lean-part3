module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice00
public import FiniteTopologyTwelveSevenThreeArchivedRouteListCoverage

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem Slice00ParentChunk07_coverage :
    checkRegrowthRoster Slice00ParentChunk07 Slice00Routes = true := by
  apply checkRegrowthRoster_of_list
  decide +kernel

#print axioms Slice00ParentChunk07_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
