module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice20
public import FiniteTopologyTwelveSevenThreeArchivedTargetKeys

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem Slice20_dispositions :
    Slice20Routes.all (dispositionCheck archivedDeniedTargetKeys) = true := rfl

#print axioms Slice20_dispositions

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
