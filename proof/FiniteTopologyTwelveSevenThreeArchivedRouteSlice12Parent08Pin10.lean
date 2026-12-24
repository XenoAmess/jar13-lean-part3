module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice12Parent08
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice12Parent08_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice12Parent08 10).all (fun inserted =>
      (parentRouteKeys slice12Parent08 Slice12Routes).contains
        (candidateKey slice12Parent08 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice12Parent08 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice12Parent08_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
