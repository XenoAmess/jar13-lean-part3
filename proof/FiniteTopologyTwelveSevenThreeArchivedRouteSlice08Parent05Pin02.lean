module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice08Parent05
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice08Parent05_pin02_coverage :
    (beatInsertionDescriptorsAt 11 slice08Parent05 2).all (fun inserted =>
      (parentRouteKeys slice08Parent05 Slice08Routes).contains
        (candidateKey slice08Parent05 2 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice08Parent05 2 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice08Parent05_pin02_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
