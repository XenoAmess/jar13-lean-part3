module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice18
public import FiniteTopologyTwelveSevenThreeArchivedTargetKeys

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem Slice18_dispositions :
    Slice18Routes.all (dispositionCheck archivedDeniedTargetKeys) = true := rfl

#print axioms Slice18_dispositions

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
