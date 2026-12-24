module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice07Parent14
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice07Parent14_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice07Parent14 1).all (fun inserted =>
      (parentRouteKeys slice07Parent14 Slice07Routes).contains
        (candidateKey slice07Parent14 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice07Parent14 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice07Parent14_pin01_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
