module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice04Parent14
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice04Parent14_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent14 8).all (fun inserted =>
      (parentRouteKeys slice04Parent14 Slice04Routes).contains
        (candidateKey slice04Parent14 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent14 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent14_pin08_coverage

theorem slice04Parent14_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent14 9).all (fun inserted =>
      (parentRouteKeys slice04Parent14 Slice04Routes).contains
        (candidateKey slice04Parent14 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent14 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent14_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
