module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice12

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice12Parent09 : Rows := [1824, 2032, 1984, 2033, 0, 0, 0, 0, 0, 0, 0]

theorem slice12Parent09_original_address : Slice12Parents[9]? = some slice12Parent09 := rfl

#print axioms slice12Parent09_original_address

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
