module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice09Parent11
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice09Parent11_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice09Parent11 10).all (fun inserted =>
      (parentRouteKeys slice09Parent11 Slice09Routes).contains
        (candidateKey slice09Parent11 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice09Parent11 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice09Parent11_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
