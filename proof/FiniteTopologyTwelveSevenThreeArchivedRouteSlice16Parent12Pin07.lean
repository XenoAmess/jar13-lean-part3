module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice16Parent12
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice16Parent12_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice16Parent12 7).all (fun inserted =>
      (parentRouteKeys slice16Parent12 Slice16Routes).contains
        (candidateKey slice16Parent12 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice16Parent12 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice16Parent12_pin07_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
