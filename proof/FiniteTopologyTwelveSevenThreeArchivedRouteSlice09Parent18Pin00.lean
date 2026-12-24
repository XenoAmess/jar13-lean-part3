module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice09Parent18
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice09Parent18_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice09Parent18 0).all (fun inserted =>
      (parentRouteKeys slice09Parent18 Slice09Routes).contains
        (candidateKey slice09Parent18 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice09Parent18 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice09Parent18_pin00_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
