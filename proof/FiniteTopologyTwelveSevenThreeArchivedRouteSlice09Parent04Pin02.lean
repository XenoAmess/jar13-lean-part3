module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice09Parent04
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice09Parent04_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice09Parent04 2).all (fun inserted =>
      (parentRouteKeys slice09Parent04 Slice09Routes).contains
        (candidateKey slice09Parent04 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice09Parent04 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice09Parent04_pin02_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
