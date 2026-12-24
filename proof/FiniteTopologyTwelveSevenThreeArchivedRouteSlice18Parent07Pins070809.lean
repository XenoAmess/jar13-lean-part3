module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice18Parent07
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice18Parent07_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice18Parent07 7).all (fun inserted =>
      (parentRouteKeys slice18Parent07 Slice18Routes).contains
        (candidateKey slice18Parent07 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice18Parent07 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice18Parent07_pin07_coverage

theorem slice18Parent07_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice18Parent07 8).all (fun inserted =>
      (parentRouteKeys slice18Parent07 Slice18Routes).contains
        (candidateKey slice18Parent07 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice18Parent07 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice18Parent07_pin08_coverage

theorem slice18Parent07_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice18Parent07 9).all (fun inserted =>
      (parentRouteKeys slice18Parent07 Slice18Routes).contains
        (candidateKey slice18Parent07 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice18Parent07 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice18Parent07_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
