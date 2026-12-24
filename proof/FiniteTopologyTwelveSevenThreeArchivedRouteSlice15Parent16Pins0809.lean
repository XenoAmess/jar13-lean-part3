module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice15Parent16
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice15Parent16_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice15Parent16 8).all (fun inserted =>
      (parentRouteKeys slice15Parent16 Slice15Routes).contains
        (candidateKey slice15Parent16 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice15Parent16 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice15Parent16_pin08_coverage

theorem slice15Parent16_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice15Parent16 9).all (fun inserted =>
      (parentRouteKeys slice15Parent16 Slice15Routes).contains
        (candidateKey slice15Parent16 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice15Parent16 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice15Parent16_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
