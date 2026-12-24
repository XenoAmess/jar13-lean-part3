module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice16Parent00
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice16Parent00_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice16Parent00 2).all (fun inserted =>
      (parentRouteKeys slice16Parent00 Slice16Routes).contains
        (candidateKey slice16Parent00 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice16Parent00 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice16Parent00_pin02_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
