module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice13Parent09
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice13Parent09_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice13Parent09 0).all (fun inserted =>
      (parentRouteKeys slice13Parent09 Slice13Routes).contains
        (candidateKey slice13Parent09 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice13Parent09 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice13Parent09_pin00_coverage

theorem slice13Parent09_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice13Parent09 1).all (fun inserted =>
      (parentRouteKeys slice13Parent09 Slice13Routes).contains
        (candidateKey slice13Parent09 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice13Parent09 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice13Parent09_pin01_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
