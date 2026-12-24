module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice10Parent14
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice10Parent14_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice10Parent14 1).all (fun inserted =>
      (parentRouteKeys slice10Parent14 Slice10Routes).contains
        (candidateKey slice10Parent14 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice10Parent14 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice10Parent14_pin01_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
