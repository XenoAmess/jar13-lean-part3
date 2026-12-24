module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice15Parent14
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice15Parent14_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice15Parent14 4).all (fun inserted =>
      (parentRouteKeys slice15Parent14 Slice15Routes).contains
        (candidateKey slice15Parent14 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice15Parent14 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice15Parent14_pin04_coverage

theorem slice15Parent14_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice15Parent14 5).all (fun inserted =>
      (parentRouteKeys slice15Parent14 Slice15Routes).contains
        (candidateKey slice15Parent14 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice15Parent14 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice15Parent14_pin05_coverage

theorem slice15Parent14_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice15Parent14 6).all (fun inserted =>
      (parentRouteKeys slice15Parent14 Slice15Routes).contains
        (candidateKey slice15Parent14 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice15Parent14 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice15Parent14_pin06_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
