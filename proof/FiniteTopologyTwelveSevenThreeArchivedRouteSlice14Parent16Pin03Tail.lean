module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice14Parent16
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinWindows

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice14Parent16_pin03_tail :
    checkPinTail slice14Parent16 Slice14Routes 3 320 = true := by
  decide +kernel

#print axioms slice14Parent16_pin03_tail

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
