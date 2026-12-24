module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice06Parent19
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice06Parent19_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice06Parent19 9).all (fun inserted =>
      (parentRouteKeys slice06Parent19 Slice06Routes).contains
        (candidateKey slice06Parent19 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice06Parent19 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice06Parent19_pin09_coverage

theorem slice06Parent19_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice06Parent19 10).all (fun inserted =>
      (parentRouteKeys slice06Parent19 Slice06Routes).contains
        (candidateKey slice06Parent19 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice06Parent19 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice06Parent19_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
