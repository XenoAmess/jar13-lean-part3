module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice07Parent08
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice07Parent08_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice07Parent08 10).all (fun inserted =>
      (parentRouteKeys slice07Parent08 Slice07Routes).contains
        (candidateKey slice07Parent08 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice07Parent08 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice07Parent08_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
