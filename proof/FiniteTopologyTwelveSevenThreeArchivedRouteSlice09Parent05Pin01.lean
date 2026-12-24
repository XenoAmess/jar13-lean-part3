module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice09Parent05
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice09Parent05_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice09Parent05 1).all (fun inserted =>
      (parentRouteKeys slice09Parent05 Slice09Routes).contains
        (candidateKey slice09Parent05 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice09Parent05 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice09Parent05_pin01_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
