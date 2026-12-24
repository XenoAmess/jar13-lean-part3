module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice03

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice03Parent10 : Rows := [1024, 1537, 2033, 2035, 0, 0, 0, 0, 0, 0, 0]

theorem slice03Parent10_original_address : Slice03Parents[10]? = some slice03Parent10 := rfl

#print axioms slice03Parent10_original_address

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
