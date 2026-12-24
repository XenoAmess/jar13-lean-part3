module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice12

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice12Parent01 : Rows := [1792, 2032, 2032, 2033, 0, 0, 0, 0, 0, 0, 0]

theorem slice12Parent01_original_address : Slice12Parents[1]? = some slice12Parent01 := rfl

#print axioms slice12Parent01_original_address

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
