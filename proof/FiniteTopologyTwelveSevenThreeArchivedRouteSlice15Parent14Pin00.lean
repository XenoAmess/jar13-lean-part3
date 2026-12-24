module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice15Parent14
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice15Parent14_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice15Parent14 0).all (fun inserted =>
      (parentRouteKeys slice15Parent14 Slice15Routes).contains
        (candidateKey slice15Parent14 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice15Parent14 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice15Parent14_pin00_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
