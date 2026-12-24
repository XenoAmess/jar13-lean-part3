module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice02Parent10
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice02Parent10_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice02Parent10 3).all (fun inserted =>
      (parentRouteKeys slice02Parent10 Slice02Routes).contains
        (candidateKey slice02Parent10 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice02Parent10 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice02Parent10_pin03_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
