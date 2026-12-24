module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice09Parent02
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice09Parent02_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice09Parent02 1).all (fun inserted =>
      (parentRouteKeys slice09Parent02 Slice09Routes).contains
        (candidateKey slice09Parent02 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice09Parent02 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice09Parent02_pin01_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
