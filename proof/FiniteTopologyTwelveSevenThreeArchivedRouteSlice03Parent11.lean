module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice03

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice03Parent11 : Rows := [1024, 1792, 2033, 2033, 0, 0, 0, 0, 0, 0, 0]

theorem slice03Parent11_original_address : Slice03Parents[11]? = some slice03Parent11 := rfl

#print axioms slice03Parent11_original_address

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
