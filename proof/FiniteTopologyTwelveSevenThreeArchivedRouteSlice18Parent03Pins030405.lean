module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice18Parent03
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice18Parent03_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice18Parent03 3).all (fun inserted =>
      (parentRouteKeys slice18Parent03 Slice18Routes).contains
        (candidateKey slice18Parent03 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice18Parent03 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice18Parent03_pin03_coverage

theorem slice18Parent03_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice18Parent03 4).all (fun inserted =>
      (parentRouteKeys slice18Parent03 Slice18Routes).contains
        (candidateKey slice18Parent03 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice18Parent03 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice18Parent03_pin04_coverage

theorem slice18Parent03_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice18Parent03 5).all (fun inserted =>
      (parentRouteKeys slice18Parent03 Slice18Routes).contains
        (candidateKey slice18Parent03 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice18Parent03 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice18Parent03_pin05_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
