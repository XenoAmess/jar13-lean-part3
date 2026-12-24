module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice04

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice04Parent13 : Rows := [1024, 2032, 2016, 2033, 0, 0, 0, 0, 0, 0, 0]

theorem slice04Parent13_original_address : Slice04Parents[13]? = some slice04Parent13 := rfl

#print axioms slice04Parent13_original_address

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
