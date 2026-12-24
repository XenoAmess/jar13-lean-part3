module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice06Parent16
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice06Parent16_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice06Parent16 7).all (fun inserted =>
      (parentRouteKeys slice06Parent16 Slice06Routes).contains
        (candidateKey slice06Parent16 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice06Parent16 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice06Parent16_pin07_coverage

theorem slice06Parent16_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice06Parent16 8).all (fun inserted =>
      (parentRouteKeys slice06Parent16 Slice06Routes).contains
        (candidateKey slice06Parent16 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice06Parent16 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice06Parent16_pin08_coverage

theorem slice06Parent16_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice06Parent16 9).all (fun inserted =>
      (parentRouteKeys slice06Parent16 Slice06Routes).contains
        (candidateKey slice06Parent16 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice06Parent16 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice06Parent16_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
