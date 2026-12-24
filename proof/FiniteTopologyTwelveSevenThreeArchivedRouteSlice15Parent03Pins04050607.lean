module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice15Parent03
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice15Parent03_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice15Parent03 4).all (fun inserted =>
      (parentRouteKeys slice15Parent03 Slice15Routes).contains
        (candidateKey slice15Parent03 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice15Parent03 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice15Parent03_pin04_coverage

theorem slice15Parent03_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice15Parent03 5).all (fun inserted =>
      (parentRouteKeys slice15Parent03 Slice15Routes).contains
        (candidateKey slice15Parent03 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice15Parent03 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice15Parent03_pin05_coverage

theorem slice15Parent03_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice15Parent03 6).all (fun inserted =>
      (parentRouteKeys slice15Parent03 Slice15Routes).contains
        (candidateKey slice15Parent03 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice15Parent03 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice15Parent03_pin06_coverage

theorem slice15Parent03_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice15Parent03 7).all (fun inserted =>
      (parentRouteKeys slice15Parent03 Slice15Routes).contains
        (candidateKey slice15Parent03 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice15Parent03 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice15Parent03_pin07_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
