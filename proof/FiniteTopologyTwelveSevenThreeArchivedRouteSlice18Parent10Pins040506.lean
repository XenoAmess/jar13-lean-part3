module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice18Parent10
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice18Parent10_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice18Parent10 4).all (fun inserted =>
      (parentRouteKeys slice18Parent10 Slice18Routes).contains
        (candidateKey slice18Parent10 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice18Parent10 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice18Parent10_pin04_coverage

theorem slice18Parent10_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice18Parent10 5).all (fun inserted =>
      (parentRouteKeys slice18Parent10 Slice18Routes).contains
        (candidateKey slice18Parent10 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice18Parent10 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice18Parent10_pin05_coverage

theorem slice18Parent10_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice18Parent10 6).all (fun inserted =>
      (parentRouteKeys slice18Parent10 Slice18Routes).contains
        (candidateKey slice18Parent10 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice18Parent10 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice18Parent10_pin06_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
