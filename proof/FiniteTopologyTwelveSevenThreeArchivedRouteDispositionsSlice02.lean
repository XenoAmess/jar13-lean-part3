module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice02
public import FiniteTopologyTwelveSevenThreeArchivedTargetKeys

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem Slice02_dispositions :
    Slice02Routes.all (dispositionCheck archivedDeniedTargetKeys) = true := rfl

#print axioms Slice02_dispositions

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
