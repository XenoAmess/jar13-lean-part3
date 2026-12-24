module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice08Parent05
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice08Parent05_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice08Parent05 8).all (fun inserted =>
      (parentRouteKeys slice08Parent05 Slice08Routes).contains
        (candidateKey slice08Parent05 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice08Parent05 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice08Parent05_pin08_coverage

theorem slice08Parent05_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice08Parent05 9).all (fun inserted =>
      (parentRouteKeys slice08Parent05 Slice08Routes).contains
        (candidateKey slice08Parent05 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice08Parent05 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice08Parent05_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
