module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice16

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice16Parent12 : Rows := [2000, 2016, 2032, 2035, 0, 0, 0, 0, 0, 0, 0]

theorem slice16Parent12_original_address : Slice16Parents[12]? = some slice16Parent12 := rfl

#print axioms slice16Parent12_original_address

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
