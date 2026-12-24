module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent18
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice05Parent18_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice05Parent18 1).all (fun inserted =>
      (parentRouteKeys slice05Parent18 Slice05Routes).contains
        (candidateKey slice05Parent18 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice05Parent18 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice05Parent18_pin01_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
