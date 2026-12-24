module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice15Parent03
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice15Parent03_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice15Parent03 8).all (fun inserted =>
      (parentRouteKeys slice15Parent03 Slice15Routes).contains
        (candidateKey slice15Parent03 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice15Parent03 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice15Parent03_pin08_coverage

theorem slice15Parent03_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice15Parent03 9).all (fun inserted =>
      (parentRouteKeys slice15Parent03 Slice15Routes).contains
        (candidateKey slice15Parent03 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice15Parent03 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice15Parent03_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
