module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent05
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice13Parent05_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice13Parent05 10).all (fun inserted =>
      (parentRouteKeys slice13Parent05 Slice13Routes).contains
        (candidateKey slice13Parent05 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice13Parent05 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice13Parent05_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
