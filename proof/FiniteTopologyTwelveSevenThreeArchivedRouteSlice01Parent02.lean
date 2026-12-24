module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice01

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice01Parent02 : Rows := [256, 1536, 2033, 2033, 0, 0, 0, 0, 0, 0, 0]

theorem slice01Parent02_original_address : Slice01Parents[2]? = some slice01Parent02 := rfl

#print axioms slice01Parent02_original_address

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
