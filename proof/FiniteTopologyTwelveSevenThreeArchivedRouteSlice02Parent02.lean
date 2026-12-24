module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice02

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice02Parent02 : Rows := [512, 2032, 1024, 2033, 0, 0, 0, 0, 0, 0, 0]

theorem slice02Parent02_original_address : Slice02Parents[2]? = some slice02Parent02 := rfl

#print axioms slice02Parent02_original_address

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
