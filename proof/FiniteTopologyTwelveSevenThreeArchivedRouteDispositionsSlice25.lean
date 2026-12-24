module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice25
public import FiniteTopologyTwelveSevenThreeArchivedTargetKeys

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem Slice25_dispositions :
    Slice25Routes.all (dispositionCheck archivedDeniedTargetKeys) = true := rfl

#print axioms Slice25_dispositions

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
