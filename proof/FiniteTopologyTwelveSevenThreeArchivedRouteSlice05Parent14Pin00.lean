module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice05Parent14
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice05Parent14_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice05Parent14 0).all (fun inserted =>
      (parentRouteKeys slice05Parent14 Slice05Routes).contains
        (candidateKey slice05Parent14 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice05Parent14 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice05Parent14_pin00_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
