module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice02Parent15
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice02Parent15_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice02Parent15 10).all (fun inserted =>
      (parentRouteKeys slice02Parent15 Slice02Routes).contains
        (candidateKey slice02Parent15 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice02Parent15 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice02Parent15_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
