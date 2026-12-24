module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice08Parent11
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinWindows

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice08Parent11_pin03_tail :
    checkPinTail slice08Parent11 Slice08Routes 3 544 = true := by
  decide +kernel

#print axioms slice08Parent11_pin03_tail

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
