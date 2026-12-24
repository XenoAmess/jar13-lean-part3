module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice02

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice02Parent12 : Rows := [992, 1024, 2032, 2035, 0, 0, 0, 0, 0, 0, 0]

theorem slice02Parent12_original_address : Slice02Parents[12]? = some slice02Parent12 := rfl

#print axioms slice02Parent12_original_address

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
