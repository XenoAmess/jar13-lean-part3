module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice02Parent17
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice02Parent17_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice02Parent17 10).all (fun inserted =>
      (parentRouteKeys slice02Parent17 Slice02Routes).contains
        (candidateKey slice02Parent17 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice02Parent17 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice02Parent17_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
