module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice15Parent06
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice15Parent06_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice15Parent06 10).all (fun inserted =>
      (parentRouteKeys slice15Parent06 Slice15Routes).contains
        (candidateKey slice15Parent06 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice15Parent06 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice15Parent06_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
