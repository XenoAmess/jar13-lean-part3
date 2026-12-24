module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice12

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice12Parent12 : Rows := [1840, 1984, 2033, 2034, 0, 0, 0, 0, 0, 0, 0]

theorem slice12Parent12_original_address : Slice12Parents[12]? = some slice12Parent12 := rfl

#print axioms slice12Parent12_original_address

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
