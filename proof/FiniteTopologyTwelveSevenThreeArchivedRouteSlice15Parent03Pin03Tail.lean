module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice15Parent03
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinWindows

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice15Parent03_pin03_tail :
    checkPinTail slice15Parent03 Slice15Routes 3 320 = true := by
  decide +kernel

#print axioms slice15Parent03_pin03_tail

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
