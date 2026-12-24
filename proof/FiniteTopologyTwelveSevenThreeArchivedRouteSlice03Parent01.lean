module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice03

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice03Parent01 : Rows := [1024, 1024, 2032, 2035, 0, 0, 0, 0, 0, 0, 0]

theorem slice03Parent01_original_address : Slice03Parents[1]? = some slice03Parent01 := rfl

#print axioms slice03Parent01_original_address

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
