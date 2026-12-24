module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice01

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice01Parent05 : Rows := [384, 1536, 2032, 2035, 0, 0, 0, 0, 0, 0, 0]

theorem slice01Parent05_original_address : Slice01Parents[5]? = some slice01Parent05 := rfl

#print axioms slice01Parent05_original_address

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
