module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice08Parent03
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice08Parent03_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice08Parent03 3).all (fun inserted =>
      (parentRouteKeys slice08Parent03 Slice08Routes).contains
        (candidateKey slice08Parent03 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice08Parent03 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice08Parent03_pin03_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
