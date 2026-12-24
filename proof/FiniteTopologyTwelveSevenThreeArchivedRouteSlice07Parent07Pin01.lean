module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice07Parent07
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice07Parent07_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice07Parent07 1).all (fun inserted =>
      (parentRouteKeys slice07Parent07 Slice07Routes).contains
        (candidateKey slice07Parent07 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice07Parent07 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice07Parent07_pin01_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
