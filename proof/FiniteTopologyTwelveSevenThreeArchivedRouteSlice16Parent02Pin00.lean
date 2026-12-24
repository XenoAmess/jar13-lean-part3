module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice16Parent02
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice16Parent02_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice16Parent02 0).all (fun inserted =>
      (parentRouteKeys slice16Parent02 Slice16Routes).contains
        (candidateKey slice16Parent02 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice16Parent02 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice16Parent02_pin00_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
