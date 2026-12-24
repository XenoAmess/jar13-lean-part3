module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice06Parent06
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice06Parent06_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice06Parent06 7).all (fun inserted =>
      (parentRouteKeys slice06Parent06 Slice06Routes).contains
        (candidateKey slice06Parent06 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice06Parent06 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice06Parent06_pin07_coverage

theorem slice06Parent06_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice06Parent06 8).all (fun inserted =>
      (parentRouteKeys slice06Parent06 Slice06Routes).contains
        (candidateKey slice06Parent06 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice06Parent06 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice06Parent06_pin08_coverage

theorem slice06Parent06_pin09_coverage :
    (beatInsertionDescriptorsAt 11 slice06Parent06 9).all (fun inserted =>
      (parentRouteKeys slice06Parent06 Slice06Routes).contains
        (candidateKey slice06Parent06 9 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice06Parent06 9 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice06Parent06_pin09_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
