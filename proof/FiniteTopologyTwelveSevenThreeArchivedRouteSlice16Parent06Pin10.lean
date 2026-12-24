module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice16Parent06
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice16Parent06_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice16Parent06 10).all (fun inserted =>
      (parentRouteKeys slice16Parent06 Slice16Routes).contains
        (candidateKey slice16Parent06 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice16Parent06 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice16Parent06_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
