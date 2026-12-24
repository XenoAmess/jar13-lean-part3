module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice21
public import FiniteTopologyTwelveSevenThreeArchivedTargetKeys

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem Slice21_dispositions :
    Slice21Routes.all (dispositionCheck archivedDeniedTargetKeys) = true := rfl

#print axioms Slice21_dispositions

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
