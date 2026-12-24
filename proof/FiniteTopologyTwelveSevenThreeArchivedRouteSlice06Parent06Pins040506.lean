module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice06Parent06
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice06Parent06_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice06Parent06 4).all (fun inserted =>
      (parentRouteKeys slice06Parent06 Slice06Routes).contains
        (candidateKey slice06Parent06 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice06Parent06 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice06Parent06_pin04_coverage

theorem slice06Parent06_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice06Parent06 5).all (fun inserted =>
      (parentRouteKeys slice06Parent06 Slice06Routes).contains
        (candidateKey slice06Parent06 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice06Parent06 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice06Parent06_pin05_coverage

theorem slice06Parent06_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice06Parent06 6).all (fun inserted =>
      (parentRouteKeys slice06Parent06 Slice06Routes).contains
        (candidateKey slice06Parent06 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice06Parent06 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice06Parent06_pin06_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
