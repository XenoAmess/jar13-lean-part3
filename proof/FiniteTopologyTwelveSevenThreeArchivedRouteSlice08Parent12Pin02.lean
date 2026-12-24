module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice08Parent12
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice08Parent12_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice08Parent12 2).all (fun inserted =>
      (parentRouteKeys slice08Parent12 Slice08Routes).contains
        (candidateKey slice08Parent12 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice08Parent12 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice08Parent12_pin02_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
