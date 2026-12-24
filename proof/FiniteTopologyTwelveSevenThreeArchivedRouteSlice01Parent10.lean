module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice01

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice01Parent10 : Rows := [448, 2032, 1536, 2033, 0, 0, 0, 0, 0, 0, 0]

theorem slice01Parent10_original_address : Slice01Parents[10]? = some slice01Parent10 := rfl

#print axioms slice01Parent10_original_address

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
