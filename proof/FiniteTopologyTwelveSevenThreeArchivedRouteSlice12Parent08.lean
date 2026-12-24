module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice12

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice12Parent08 : Rows := [1808, 2032, 2016, 2033, 0, 0, 0, 0, 0, 0, 0]

theorem slice12Parent08_original_address : Slice12Parents[8]? = some slice12Parent08 := rfl

#print axioms slice12Parent08_original_address

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
