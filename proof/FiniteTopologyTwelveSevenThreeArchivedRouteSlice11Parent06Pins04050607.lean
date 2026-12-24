module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice11Parent06
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice11Parent06_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice11Parent06 4).all (fun inserted =>
      (parentRouteKeys slice11Parent06 Slice11Routes).contains
        (candidateKey slice11Parent06 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice11Parent06 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice11Parent06_pin04_coverage

theorem slice11Parent06_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice11Parent06 5).all (fun inserted =>
      (parentRouteKeys slice11Parent06 Slice11Routes).contains
        (candidateKey slice11Parent06 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice11Parent06 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice11Parent06_pin05_coverage

theorem slice11Parent06_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice11Parent06 6).all (fun inserted =>
      (parentRouteKeys slice11Parent06 Slice11Routes).contains
        (candidateKey slice11Parent06 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice11Parent06 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice11Parent06_pin06_coverage

theorem slice11Parent06_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice11Parent06 7).all (fun inserted =>
      (parentRouteKeys slice11Parent06 Slice11Routes).contains
        (candidateKey slice11Parent06 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice11Parent06 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice11Parent06_pin07_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
