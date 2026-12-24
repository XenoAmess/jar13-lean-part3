module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice06Parent03
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice06Parent03_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice06Parent03 8).all (fun inserted =>
      (parentRouteKeys slice06Parent03 Slice06Routes).contains
        (candidateKey slice06Parent03 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice06Parent03 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice06Parent03_pin08_coverage

theorem slice06Parent03_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice06Parent03 9).all (fun inserted =>
      (parentRouteKeys slice06Parent03 Slice06Routes).contains
        (candidateKey slice06Parent03 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice06Parent03 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice06Parent03_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
