module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice01

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice01Parent07 : Rows := [384, 2032, 1536, 2033, 0, 0, 0, 0, 0, 0, 0]

theorem slice01Parent07_original_address : Slice01Parents[7]? = some slice01Parent07 := rfl

#print axioms slice01Parent07_original_address

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
