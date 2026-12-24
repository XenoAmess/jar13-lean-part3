module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice02Parent08
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice02Parent08_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice02Parent08 2).all (fun inserted =>
      (parentRouteKeys slice02Parent08 Slice02Routes).contains
        (candidateKey slice02Parent08 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice02Parent08 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice02Parent08_pin02_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
