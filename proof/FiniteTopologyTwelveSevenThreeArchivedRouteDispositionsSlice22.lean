module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice22
public import FiniteTopologyTwelveSevenThreeArchivedTargetKeys

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem Slice22_dispositions :
    Slice22Routes.all (dispositionCheck archivedDeniedTargetKeys) = true := rfl

#print axioms Slice22_dispositions

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
