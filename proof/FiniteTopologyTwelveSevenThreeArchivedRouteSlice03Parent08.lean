module

public import FiniteTopologyTwelveSevenThreeArchivedRouteDataSlice03

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

def slice03Parent08 : Rows := [1024, 1536, 2033, 2033, 0, 0, 0, 0, 0, 0, 0]

theorem slice03Parent08_original_address : Slice03Parents[8]? = some slice03Parent08 := rfl

#print axioms slice03Parent08_original_address

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
