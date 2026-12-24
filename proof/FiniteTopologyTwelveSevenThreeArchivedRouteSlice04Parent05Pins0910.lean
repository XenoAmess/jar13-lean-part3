module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice04Parent05
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice04Parent05_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent05 9).all (fun inserted =>
      (parentRouteKeys slice04Parent05 Slice04Routes).contains
        (candidateKey slice04Parent05 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent05 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent05_pin09_coverage

theorem slice04Parent05_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent05 10).all (fun inserted =>
      (parentRouteKeys slice04Parent05 Slice04Routes).contains
        (candidateKey slice04Parent05 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent05 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent05_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
