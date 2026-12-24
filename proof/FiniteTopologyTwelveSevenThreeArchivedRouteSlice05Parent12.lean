module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice05

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice05Parent12 : Rows := [1024, 2033, 2033, 1537, 0, 0, 0, 0, 0, 0, 0]

theorem slice05Parent12_original_address : Slice05Parents[12]? = some slice05Parent12 := rfl

#print axioms slice05Parent12_original_address

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
