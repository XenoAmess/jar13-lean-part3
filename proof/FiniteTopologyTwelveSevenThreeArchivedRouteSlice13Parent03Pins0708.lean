module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent03
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice13Parent03_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice13Parent03 7).all (fun inserted =>
      (parentRouteKeys slice13Parent03 Slice13Routes).contains
        (candidateKey slice13Parent03 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice13Parent03 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice13Parent03_pin07_coverage

theorem slice13Parent03_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice13Parent03 8).all (fun inserted =>
      (parentRouteKeys slice13Parent03 Slice13Routes).contains
        (candidateKey slice13Parent03 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice13Parent03 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice13Parent03_pin08_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
