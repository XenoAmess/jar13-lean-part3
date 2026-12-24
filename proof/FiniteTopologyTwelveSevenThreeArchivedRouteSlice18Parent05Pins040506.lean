module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice18Parent05
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice18Parent05_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice18Parent05 4).all (fun inserted =>
      (parentRouteKeys slice18Parent05 Slice18Routes).contains
        (candidateKey slice18Parent05 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice18Parent05 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice18Parent05_pin04_coverage

theorem slice18Parent05_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice18Parent05 5).all (fun inserted =>
      (parentRouteKeys slice18Parent05 Slice18Routes).contains
        (candidateKey slice18Parent05 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice18Parent05 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice18Parent05_pin05_coverage

theorem slice18Parent05_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice18Parent05 6).all (fun inserted =>
      (parentRouteKeys slice18Parent05 Slice18Routes).contains
        (candidateKey slice18Parent05 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice18Parent05 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice18Parent05_pin06_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
