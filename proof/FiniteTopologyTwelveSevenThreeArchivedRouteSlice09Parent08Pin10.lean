module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice09Parent08
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice09Parent08_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice09Parent08 10).all (fun inserted =>
      (parentRouteKeys slice09Parent08 Slice09Routes).contains
        (candidateKey slice09Parent08 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice09Parent08 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice09Parent08_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
