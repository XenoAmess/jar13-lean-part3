module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice04

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice04Parent01 : Rows := [1024, 2016, 2033, 2035, 0, 0, 0, 0, 0, 0, 0]

theorem slice04Parent01_original_address : Slice04Parents[1]? = some slice04Parent01 := rfl

#print axioms slice04Parent01_original_address

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
