module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent06
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice05Parent06_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice05Parent06 10).all (fun inserted =>
      (parentRouteKeys slice05Parent06 Slice05Routes).contains
        (candidateKey slice05Parent06 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice05Parent06 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice05Parent06_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
