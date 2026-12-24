module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice05

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice05Parent10 : Rows := [1024, 2032, 2033, 2037, 0, 0, 0, 0, 0, 0, 0]

theorem slice05Parent10_original_address : Slice05Parents[10]? = some slice05Parent10 := rfl

#print axioms slice05Parent10_original_address

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
