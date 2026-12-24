module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice14Parent08
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice14Parent08_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice14Parent08 10).all (fun inserted =>
      (parentRouteKeys slice14Parent08 Slice14Routes).contains
        (candidateKey slice14Parent08 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice14Parent08 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice14Parent08_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
