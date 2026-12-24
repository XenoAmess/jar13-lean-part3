module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice15Parent17
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice15Parent17_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice15Parent17 4).all (fun inserted =>
      (parentRouteKeys slice15Parent17 Slice15Routes).contains
        (candidateKey slice15Parent17 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice15Parent17 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice15Parent17_pin04_coverage

theorem slice15Parent17_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice15Parent17 5).all (fun inserted =>
      (parentRouteKeys slice15Parent17 Slice15Routes).contains
        (candidateKey slice15Parent17 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice15Parent17 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice15Parent17_pin05_coverage

theorem slice15Parent17_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice15Parent17 6).all (fun inserted =>
      (parentRouteKeys slice15Parent17 Slice15Routes).contains
        (candidateKey slice15Parent17 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice15Parent17 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice15Parent17_pin06_coverage

theorem slice15Parent17_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice15Parent17 7).all (fun inserted =>
      (parentRouteKeys slice15Parent17 Slice15Routes).contains
        (candidateKey slice15Parent17 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice15Parent17 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice15Parent17_pin07_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
