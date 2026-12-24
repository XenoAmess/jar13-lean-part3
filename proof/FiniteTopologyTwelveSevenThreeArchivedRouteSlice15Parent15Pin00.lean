module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice15Parent15
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice15Parent15_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice15Parent15 0).all (fun inserted =>
      (parentRouteKeys slice15Parent15 Slice15Routes).contains
        (candidateKey slice15Parent15 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice15Parent15 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice15Parent15_pin00_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
