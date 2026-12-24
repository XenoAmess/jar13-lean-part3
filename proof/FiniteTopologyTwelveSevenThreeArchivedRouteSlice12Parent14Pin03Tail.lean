module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice12Parent14
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinWindows

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice12Parent14_pin03_tail :
    checkPinTail slice12Parent14 Slice12Routes 3 320 = true := by
  decide +kernel

#print axioms slice12Parent14_pin03_tail

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
