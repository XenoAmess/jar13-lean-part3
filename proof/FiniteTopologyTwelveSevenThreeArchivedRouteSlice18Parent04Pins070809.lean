module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice18Parent04
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice18Parent04_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice18Parent04 7).all (fun inserted =>
      (parentRouteKeys slice18Parent04 Slice18Routes).contains
        (candidateKey slice18Parent04 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice18Parent04 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice18Parent04_pin07_coverage

theorem slice18Parent04_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice18Parent04 8).all (fun inserted =>
      (parentRouteKeys slice18Parent04 Slice18Routes).contains
        (candidateKey slice18Parent04 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice18Parent04 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice18Parent04_pin08_coverage

theorem slice18Parent04_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice18Parent04 9).all (fun inserted =>
      (parentRouteKeys slice18Parent04 Slice18Routes).contains
        (candidateKey slice18Parent04 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice18Parent04 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice18Parent04_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
