module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice17Parent01
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinWindows

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice17Parent01_pin03_tail :
    checkPinTail slice17Parent01 Slice17Routes 3 320 = true := by
  decide +kernel

#print axioms slice17Parent01_pin03_tail

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
