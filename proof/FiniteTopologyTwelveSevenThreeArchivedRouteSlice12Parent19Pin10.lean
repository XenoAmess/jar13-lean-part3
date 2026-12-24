module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice12Parent19
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice12Parent19_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice12Parent19 10).all (fun inserted =>
      (parentRouteKeys slice12Parent19 Slice12Routes).contains
        (candidateKey slice12Parent19 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice12Parent19 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice12Parent19_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
