module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice08Parent00
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice08Parent00_pin03_coverage :
    (beatInsertionDescriptorsAt 11 slice08Parent00 3).all (fun inserted =>
      (parentRouteKeys slice08Parent00 Slice08Routes).contains
        (candidateKey slice08Parent00 3 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice08Parent00 3 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice08Parent00_pin03_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
