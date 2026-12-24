module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice12

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice12Parent05 : Rows := [1792, 2032, 2033, 2017, 0, 0, 0, 0, 0, 0, 0]

theorem slice12Parent05_original_address : Slice12Parents[5]? = some slice12Parent05 := rfl

#print axioms slice12Parent05_original_address

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
