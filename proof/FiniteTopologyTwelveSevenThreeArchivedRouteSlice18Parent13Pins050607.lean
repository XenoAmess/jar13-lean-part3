module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice18Parent13
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice18Parent13_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice18Parent13 5).all (fun inserted =>
      (parentRouteKeys slice18Parent13 Slice18Routes).contains
        (candidateKey slice18Parent13 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice18Parent13 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice18Parent13_pin05_coverage

theorem slice18Parent13_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice18Parent13 6).all (fun inserted =>
      (parentRouteKeys slice18Parent13 Slice18Routes).contains
        (candidateKey slice18Parent13 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice18Parent13 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice18Parent13_pin06_coverage

theorem slice18Parent13_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice18Parent13 7).all (fun inserted =>
      (parentRouteKeys slice18Parent13 Slice18Routes).contains
        (candidateKey slice18Parent13 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice18Parent13 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice18Parent13_pin07_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
