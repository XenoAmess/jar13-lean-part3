module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice08Parent06
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice08Parent06_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice08Parent06 8).all (fun inserted =>
      (parentRouteKeys slice08Parent06 Slice08Routes).contains
        (candidateKey slice08Parent06 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice08Parent06 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice08Parent06_pin08_coverage

theorem slice08Parent06_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice08Parent06 9).all (fun inserted =>
      (parentRouteKeys slice08Parent06 Slice08Routes).contains
        (candidateKey slice08Parent06 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice08Parent06 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice08Parent06_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
