module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent00
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice05Parent00_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice05Parent00 10).all (fun inserted =>
      (parentRouteKeys slice05Parent00 Slice05Routes).contains
        (candidateKey slice05Parent00 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice05Parent00 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice05Parent00_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
