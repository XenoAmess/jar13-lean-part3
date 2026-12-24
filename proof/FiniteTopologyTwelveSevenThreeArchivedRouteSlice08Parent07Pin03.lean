module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice08Parent07
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice08Parent07_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice08Parent07 3).all (fun inserted =>
      (parentRouteKeys slice08Parent07 Slice08Routes).contains
        (candidateKey slice08Parent07 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice08Parent07 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice08Parent07_pin03_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
