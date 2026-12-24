module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice16Parent10
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice16Parent10_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice16Parent10 1).all (fun inserted =>
      (parentRouteKeys slice16Parent10 Slice16Routes).contains
        (candidateKey slice16Parent10 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice16Parent10 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice16Parent10_pin01_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
