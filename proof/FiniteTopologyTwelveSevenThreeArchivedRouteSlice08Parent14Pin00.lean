module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice08Parent14
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice08Parent14_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice08Parent14 0).all (fun inserted =>
      (parentRouteKeys slice08Parent14 Slice08Routes).contains
        (candidateKey slice08Parent14 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice08Parent14 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice08Parent14_pin00_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
