module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice09Parent19
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice09Parent19_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice09Parent19 10).all (fun inserted =>
      (parentRouteKeys slice09Parent19 Slice09Routes).contains
        (candidateKey slice09Parent19 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice09Parent19 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice09Parent19_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
