module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice01

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice01Parent17 : Rows := [512, 1024, 2032, 2035, 0, 0, 0, 0, 0, 0, 0]

theorem slice01Parent17_original_address : Slice01Parents[17]? = some slice01Parent17 := rfl

#print axioms slice01Parent17_original_address

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
