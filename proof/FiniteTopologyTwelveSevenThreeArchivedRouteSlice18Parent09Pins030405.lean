module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice18Parent09
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice18Parent09_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice18Parent09 3).all (fun inserted =>
      (parentRouteKeys slice18Parent09 Slice18Routes).contains
        (candidateKey slice18Parent09 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice18Parent09 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice18Parent09_pin03_coverage

theorem slice18Parent09_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice18Parent09 4).all (fun inserted =>
      (parentRouteKeys slice18Parent09 Slice18Routes).contains
        (candidateKey slice18Parent09 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice18Parent09 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice18Parent09_pin04_coverage

theorem slice18Parent09_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice18Parent09 5).all (fun inserted =>
      (parentRouteKeys slice18Parent09 Slice18Routes).contains
        (candidateKey slice18Parent09 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice18Parent09 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice18Parent09_pin05_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
