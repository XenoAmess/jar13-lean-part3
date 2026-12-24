module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice16Parent07
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice16Parent07_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice16Parent07 4).all (fun inserted =>
      (parentRouteKeys slice16Parent07 Slice16Routes).contains
        (candidateKey slice16Parent07 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice16Parent07 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice16Parent07_pin04_coverage

theorem slice16Parent07_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice16Parent07 5).all (fun inserted =>
      (parentRouteKeys slice16Parent07 Slice16Routes).contains
        (candidateKey slice16Parent07 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice16Parent07 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice16Parent07_pin05_coverage

theorem slice16Parent07_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice16Parent07 6).all (fun inserted =>
      (parentRouteKeys slice16Parent07 Slice16Routes).contains
        (candidateKey slice16Parent07 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice16Parent07 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice16Parent07_pin06_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
