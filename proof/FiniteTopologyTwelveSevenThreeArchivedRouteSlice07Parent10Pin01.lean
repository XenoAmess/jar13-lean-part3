module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice07Parent10
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice07Parent10_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice07Parent10 1).all (fun inserted =>
      (parentRouteKeys slice07Parent10 Slice07Routes).contains
        (candidateKey slice07Parent10 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice07Parent10 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice07Parent10_pin01_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
