module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice02

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice02Parent01 : Rows := [512, 1024, 2035, 2035, 0, 0, 0, 0, 0, 0, 0]

theorem slice02Parent01_original_address : Slice02Parents[1]? = some slice02Parent01 := rfl

#print axioms slice02Parent01_original_address

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
