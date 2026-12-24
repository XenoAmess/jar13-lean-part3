module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice07Parent04
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice07Parent04_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice07Parent04 2).all (fun inserted =>
      (parentRouteKeys slice07Parent04 Slice07Routes).contains
        (candidateKey slice07Parent04 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice07Parent04 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice07Parent04_pin02_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
