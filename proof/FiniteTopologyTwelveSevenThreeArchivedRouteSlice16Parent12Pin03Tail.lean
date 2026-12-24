module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice16Parent12
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinWindows

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice16Parent12_pin03_tail :
    checkPinTail slice16Parent12 Slice16Routes 3 320 = true := by
  decide +kernel

#print axioms slice16Parent12_pin03_tail

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
