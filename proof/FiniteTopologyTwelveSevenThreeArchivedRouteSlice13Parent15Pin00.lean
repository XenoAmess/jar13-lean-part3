module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent15
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice13Parent15_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice13Parent15 0).all (fun inserted =>
      (parentRouteKeys slice13Parent15 Slice13Routes).contains
        (candidateKey slice13Parent15 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice13Parent15 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice13Parent15_pin00_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
