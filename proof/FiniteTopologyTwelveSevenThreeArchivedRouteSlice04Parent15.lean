module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice04

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice04Parent15 : Rows := [1024, 2032, 2032, 1025, 0, 0, 0, 0, 0, 0, 0]

theorem slice04Parent15_original_address : Slice04Parents[15]? = some slice04Parent15 := rfl

#print axioms slice04Parent15_original_address

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
