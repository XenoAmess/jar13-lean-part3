module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent04
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice05Parent04_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice05Parent04 10).all (fun inserted =>
      (parentRouteKeys slice05Parent04 Slice05Routes).contains
        (candidateKey slice05Parent04 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice05Parent04 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice05Parent04_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
