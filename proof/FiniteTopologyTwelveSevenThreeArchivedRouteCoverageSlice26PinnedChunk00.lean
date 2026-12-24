module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice26
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinnedCoverage

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem Slice26ParentChunk00_coverage :
    checkRegrowthRoster Slice26ParentChunk00 Slice26Routes = true := by
  apply checkRegrowthRoster_of_pinned
  decide +kernel

#print axioms Slice26ParentChunk00_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
