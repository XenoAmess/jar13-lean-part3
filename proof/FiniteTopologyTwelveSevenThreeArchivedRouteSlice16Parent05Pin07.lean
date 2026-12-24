module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice16Parent05
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice16Parent05_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice16Parent05 7).all (fun inserted =>
      (parentRouteKeys slice16Parent05 Slice16Routes).contains
        (candidateKey slice16Parent05 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice16Parent05 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice16Parent05_pin07_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
