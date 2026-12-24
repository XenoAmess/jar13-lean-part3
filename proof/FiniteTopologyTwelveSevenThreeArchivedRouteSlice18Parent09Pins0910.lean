module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice18Parent09
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice18Parent09_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice18Parent09 9).all (fun inserted =>
      (parentRouteKeys slice18Parent09 Slice18Routes).contains
        (candidateKey slice18Parent09 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice18Parent09 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice18Parent09_pin09_coverage

theorem slice18Parent09_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice18Parent09 10).all (fun inserted =>
      (parentRouteKeys slice18Parent09 Slice18Routes).contains
        (candidateKey slice18Parent09 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice18Parent09 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice18Parent09_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
