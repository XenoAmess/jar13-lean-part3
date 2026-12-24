module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice08Parent16
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice08Parent16_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice08Parent16 8).all (fun inserted =>
      (parentRouteKeys slice08Parent16 Slice08Routes).contains
        (candidateKey slice08Parent16 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice08Parent16 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice08Parent16_pin08_coverage

theorem slice08Parent16_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice08Parent16 9).all (fun inserted =>
      (parentRouteKeys slice08Parent16 Slice08Routes).contains
        (candidateKey slice08Parent16 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice08Parent16 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice08Parent16_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
