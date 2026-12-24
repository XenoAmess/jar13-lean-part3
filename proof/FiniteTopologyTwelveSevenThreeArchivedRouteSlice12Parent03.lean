module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice12

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice12Parent03 : Rows := [1792, 2032, 2033, 1921, 0, 0, 0, 0, 0, 0, 0]

theorem slice12Parent03_original_address : Slice12Parents[3]? = some slice12Parent03 := rfl

#print axioms slice12Parent03_original_address

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
