module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice11Parent14
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinWindows

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice11Parent14_pin03_tail :
    checkPinTail slice11Parent14 Slice11Routes 3 416 = true := by
  decide +kernel

#print axioms slice11Parent14_pin03_tail

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
