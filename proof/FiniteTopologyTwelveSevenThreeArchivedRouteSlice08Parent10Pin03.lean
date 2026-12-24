module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice08Parent10
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice08Parent10_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice08Parent10 3).all (fun inserted =>
      (parentRouteKeys slice08Parent10 Slice08Routes).contains
        (candidateKey slice08Parent10 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice08Parent10 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice08Parent10_pin03_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
