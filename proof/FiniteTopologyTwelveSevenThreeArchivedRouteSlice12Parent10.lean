module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice12

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice12Parent10 : Rows := [1840, 1840, 1984, 1984, 0, 0, 0, 0, 0, 0, 0]

theorem slice12Parent10_original_address : Slice12Parents[10]? = some slice12Parent10 := rfl

#print axioms slice12Parent10_original_address

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
