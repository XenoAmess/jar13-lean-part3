module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice06Parent14
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice06Parent14_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice06Parent14 8).all (fun inserted =>
      (parentRouteKeys slice06Parent14 Slice06Routes).contains
        (candidateKey slice06Parent14 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice06Parent14 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice06Parent14_pin08_coverage

theorem slice06Parent14_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice06Parent14 9).all (fun inserted =>
      (parentRouteKeys slice06Parent14 Slice06Routes).contains
        (candidateKey slice06Parent14 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice06Parent14 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice06Parent14_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
