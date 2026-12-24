module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice16Parent15
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice16Parent15_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice16Parent15 4).all (fun inserted =>
      (parentRouteKeys slice16Parent15 Slice16Routes).contains
        (candidateKey slice16Parent15 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice16Parent15 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice16Parent15_pin04_coverage

theorem slice16Parent15_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice16Parent15 5).all (fun inserted =>
      (parentRouteKeys slice16Parent15 Slice16Routes).contains
        (candidateKey slice16Parent15 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice16Parent15 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice16Parent15_pin05_coverage

theorem slice16Parent15_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice16Parent15 6).all (fun inserted =>
      (parentRouteKeys slice16Parent15 Slice16Routes).contains
        (candidateKey slice16Parent15 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice16Parent15 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice16Parent15_pin06_coverage

theorem slice16Parent15_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice16Parent15 7).all (fun inserted =>
      (parentRouteKeys slice16Parent15 Slice16Routes).contains
        (candidateKey slice16Parent15 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice16Parent15 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice16Parent15_pin07_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
