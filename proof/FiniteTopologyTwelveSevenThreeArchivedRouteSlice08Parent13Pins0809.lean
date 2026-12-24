module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice08Parent13
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice08Parent13_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice08Parent13 8).all (fun inserted =>
      (parentRouteKeys slice08Parent13 Slice08Routes).contains
        (candidateKey slice08Parent13 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice08Parent13 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice08Parent13_pin08_coverage

theorem slice08Parent13_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice08Parent13 9).all (fun inserted =>
      (parentRouteKeys slice08Parent13 Slice08Routes).contains
        (candidateKey slice08Parent13 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice08Parent13 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice08Parent13_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
