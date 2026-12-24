module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice04

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice04Parent12 : Rows := [1024, 2032, 1985, 2037, 0, 0, 0, 0, 0, 0, 0]

theorem slice04Parent12_original_address : Slice04Parents[12]? = some slice04Parent12 := rfl

#print axioms slice04Parent12_original_address

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
