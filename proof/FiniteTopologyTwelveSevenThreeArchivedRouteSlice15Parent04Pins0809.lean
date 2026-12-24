module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice15Parent04
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice15Parent04_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice15Parent04 8).all (fun inserted =>
      (parentRouteKeys slice15Parent04 Slice15Routes).contains
        (candidateKey slice15Parent04 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice15Parent04 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice15Parent04_pin08_coverage

theorem slice15Parent04_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice15Parent04 9).all (fun inserted =>
      (parentRouteKeys slice15Parent04 Slice15Routes).contains
        (candidateKey slice15Parent04 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice15Parent04 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice15Parent04_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
