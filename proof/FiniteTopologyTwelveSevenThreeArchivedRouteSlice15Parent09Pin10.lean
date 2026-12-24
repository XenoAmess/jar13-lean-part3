module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice15Parent09
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice15Parent09_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice15Parent09 10).all (fun inserted =>
      (parentRouteKeys slice15Parent09 Slice15Routes).contains
        (candidateKey slice15Parent09 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice15Parent09 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice15Parent09_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
