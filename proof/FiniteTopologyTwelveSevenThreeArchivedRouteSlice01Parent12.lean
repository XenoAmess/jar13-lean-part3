module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice01

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice01Parent12 : Rows := [480, 1536, 2033, 2034, 0, 0, 0, 0, 0, 0, 0]

theorem slice01Parent12_original_address : Slice01Parents[12]? = some slice01Parent12 := rfl

#print axioms slice01Parent12_original_address

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
