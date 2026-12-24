module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent19
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice05Parent19_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice05Parent19 10).all (fun inserted =>
      (parentRouteKeys slice05Parent19 Slice05Routes).contains
        (candidateKey slice05Parent19 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice05Parent19 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice05Parent19_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
