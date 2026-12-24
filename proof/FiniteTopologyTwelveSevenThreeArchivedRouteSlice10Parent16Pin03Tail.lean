module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice10Parent16
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinWindows

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice10Parent16_pin03_tail :
    checkPinTail slice10Parent16 Slice10Routes 3 544 = true := by
  decide +kernel

#print axioms slice10Parent16_pin03_tail

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
