module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent02
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice13Parent02_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice13Parent02 3).all (fun inserted =>
      (parentRouteKeys slice13Parent02 Slice13Routes).contains
        (candidateKey slice13Parent02 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice13Parent02 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice13Parent02_pin03_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
