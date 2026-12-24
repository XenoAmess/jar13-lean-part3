module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice16Parent11
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice16Parent11_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice16Parent11 10).all (fun inserted =>
      (parentRouteKeys slice16Parent11 Slice16Routes).contains
        (candidateKey slice16Parent11 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice16Parent11 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice16Parent11_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
