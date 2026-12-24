module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice13

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice13Parent03 : Rows := [1904, 1968, 2000, 2016, 0, 0, 0, 0, 0, 0, 0]

theorem slice13Parent03_original_address : Slice13Parents[3]? = some slice13Parent03 := rfl

#print axioms slice13Parent03_original_address

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
