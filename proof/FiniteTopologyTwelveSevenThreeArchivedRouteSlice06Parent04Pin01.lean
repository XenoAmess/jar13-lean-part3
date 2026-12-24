module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice06Parent04
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice06Parent04_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice06Parent04 1).all (fun inserted =>
      (parentRouteKeys slice06Parent04 Slice06Routes).contains
        (candidateKey slice06Parent04 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice06Parent04 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice06Parent04_pin01_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
