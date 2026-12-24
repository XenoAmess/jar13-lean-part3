module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice14Parent03
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinWindows

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice14Parent03_pin03_tail :
    checkPinTail slice14Parent03 Slice14Routes 3 416 = true := by
  decide +kernel

#print axioms slice14Parent03_pin03_tail

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
