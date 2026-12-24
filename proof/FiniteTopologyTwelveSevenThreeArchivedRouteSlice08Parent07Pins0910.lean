module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice08Parent07
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice08Parent07_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice08Parent07 9).all (fun inserted =>
      (parentRouteKeys slice08Parent07 Slice08Routes).contains
        (candidateKey slice08Parent07 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice08Parent07 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice08Parent07_pin09_coverage

theorem slice08Parent07_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice08Parent07 10).all (fun inserted =>
      (parentRouteKeys slice08Parent07 Slice08Routes).contains
        (candidateKey slice08Parent07 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice08Parent07 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice08Parent07_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
