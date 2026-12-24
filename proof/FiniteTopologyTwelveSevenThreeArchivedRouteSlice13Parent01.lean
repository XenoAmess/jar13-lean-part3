module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice13

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice13Parent01 : Rows := [1904, 1920, 2032, 2035, 0, 0, 0, 0, 0, 0, 0]

theorem slice13Parent01_original_address : Slice13Parents[1]? = some slice13Parent01 := rfl

#print axioms slice13Parent01_original_address

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
