module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice18Parent18
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice18Parent18_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice18Parent18 10).all (fun inserted =>
      (parentRouteKeys slice18Parent18 Slice18Routes).contains
        (candidateKey slice18Parent18 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice18Parent18 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice18Parent18_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
