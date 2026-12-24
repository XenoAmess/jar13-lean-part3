module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent16
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice13Parent16_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice13Parent16 10).all (fun inserted =>
      (parentRouteKeys slice13Parent16 Slice13Routes).contains
        (candidateKey slice13Parent16 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice13Parent16 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice13Parent16_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
