module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice11Parent12
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinWindows

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice11Parent12_pin03_tail :
    checkPinTail slice11Parent12 Slice11Routes 3 416 = true := by
  decide +kernel

#print axioms slice11Parent12_pin03_tail

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
