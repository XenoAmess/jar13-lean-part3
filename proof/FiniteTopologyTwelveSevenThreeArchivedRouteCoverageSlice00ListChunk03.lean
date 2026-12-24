module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice00
public import FiniteTopologyTwelveSevenThreeArchivedRouteListCoverage

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem Slice00ParentChunk03_coverage :
    checkRegrowthRoster Slice00ParentChunk03 Slice00Routes = true := by
  apply checkRegrowthRoster_of_list
  decide +kernel

#print axioms Slice00ParentChunk03_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
