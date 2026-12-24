module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice08Parent04
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice08Parent04_pin00_coverage :
    (beatInsertionDescriptorsAt 11 slice08Parent04 0).all (fun inserted =>
      (parentRouteKeys slice08Parent04 Slice08Routes).contains
        (candidateKey slice08Parent04 0 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice08Parent04 0 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice08Parent04_pin00_coverage

theorem slice08Parent04_pin01_coverage :
    (beatInsertionDescriptorsAt 11 slice08Parent04 1).all (fun inserted =>
      (parentRouteKeys slice08Parent04 Slice08Routes).contains
        (candidateKey slice08Parent04 1 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice08Parent04 1 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice08Parent04_pin01_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
