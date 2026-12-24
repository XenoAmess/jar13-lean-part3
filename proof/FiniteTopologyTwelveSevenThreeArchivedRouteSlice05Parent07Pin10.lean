module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent07
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice05Parent07_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice05Parent07 10).all (fun inserted =>
      (parentRouteKeys slice05Parent07 Slice05Routes).contains
        (candidateKey slice05Parent07 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice05Parent07 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice05Parent07_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
