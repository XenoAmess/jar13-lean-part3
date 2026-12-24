module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice04Parent16
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice04Parent16_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent16 8).all (fun inserted =>
      (parentRouteKeys slice04Parent16 Slice04Routes).contains
        (candidateKey slice04Parent16 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent16 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent16_pin08_coverage

theorem slice04Parent16_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent16 9).all (fun inserted =>
      (parentRouteKeys slice04Parent16 Slice04Routes).contains
        (candidateKey slice04Parent16 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent16 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent16_pin09_coverage

theorem slice04Parent16_pin10_coverage :
    (beatInsertionDescriptorsAt 11 slice04Parent16 10).all (fun inserted =>
      (parentRouteKeys slice04Parent16 Slice04Routes).contains
        (candidateKey slice04Parent16 10 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice04Parent16 10 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice04Parent16_pin10_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
