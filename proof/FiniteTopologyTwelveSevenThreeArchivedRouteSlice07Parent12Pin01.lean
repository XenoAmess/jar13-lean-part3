module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice07Parent12
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice07Parent12_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice07Parent12 1).all (fun inserted =>
      (parentRouteKeys slice07Parent12 Slice07Routes).contains
        (candidateKey slice07Parent12 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice07Parent12 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice07Parent12_pin01_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
