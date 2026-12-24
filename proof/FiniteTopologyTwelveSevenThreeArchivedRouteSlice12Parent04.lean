module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice12

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice12Parent04 : Rows := [1792, 2032, 2033, 1985, 0, 0, 0, 0, 0, 0, 0]

theorem slice12Parent04_original_address : Slice12Parents[4]? = some slice12Parent04 := rfl

#print axioms slice12Parent04_original_address

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
