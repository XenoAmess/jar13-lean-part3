module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice10Parent02
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinWindows

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice10Parent02_pin03_tail :
    checkPinTail slice10Parent02 Slice10Routes 3 544 = true := by
  decide +kernel

#print axioms slice10Parent02_pin03_tail

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
