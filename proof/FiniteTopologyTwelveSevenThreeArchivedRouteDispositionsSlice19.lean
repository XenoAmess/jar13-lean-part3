module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice19
public import FiniteTopologyTwelveSevenThreeArchivedTargetKeys

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem Slice19_dispositions :
    Slice19Routes.all (dispositionCheck archivedDeniedTargetKeys) = true := rfl

#print axioms Slice19_dispositions

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
