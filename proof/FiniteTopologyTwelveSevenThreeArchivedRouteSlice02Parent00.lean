module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice02

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice02Parent00 : Rows := [512, 1024, 2033, 2035, 0, 0, 0, 0, 0, 0, 0]

theorem slice02Parent00_original_address : Slice02Parents[0]? = some slice02Parent00 := rfl

#print axioms slice02Parent00_original_address

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
