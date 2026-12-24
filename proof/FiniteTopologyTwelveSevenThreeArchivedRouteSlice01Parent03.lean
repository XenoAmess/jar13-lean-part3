module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice01

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice01Parent03 : Rows := [256, 1536, 2033, 2035, 0, 0, 0, 0, 0, 0, 0]

theorem slice01Parent03_original_address : Slice01Parents[3]? = some slice01Parent03 := rfl

#print axioms slice01Parent03_original_address

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
