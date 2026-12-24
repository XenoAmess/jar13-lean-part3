module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent14
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice13Parent14_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice13Parent14 9).all (fun inserted =>
      (parentRouteKeys slice13Parent14 Slice13Routes).contains
        (candidateKey slice13Parent14 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice13Parent14 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice13Parent14_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
