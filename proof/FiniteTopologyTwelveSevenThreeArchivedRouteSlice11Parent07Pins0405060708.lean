module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice11Parent07
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice11Parent07_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice11Parent07 4).all (fun inserted =>
      (parentRouteKeys slice11Parent07 Slice11Routes).contains
        (candidateKey slice11Parent07 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice11Parent07 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice11Parent07_pin04_coverage

theorem slice11Parent07_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice11Parent07 5).all (fun inserted =>
      (parentRouteKeys slice11Parent07 Slice11Routes).contains
        (candidateKey slice11Parent07 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice11Parent07 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice11Parent07_pin05_coverage

theorem slice11Parent07_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice11Parent07 6).all (fun inserted =>
      (parentRouteKeys slice11Parent07 Slice11Routes).contains
        (candidateKey slice11Parent07 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice11Parent07 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice11Parent07_pin06_coverage

theorem slice11Parent07_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice11Parent07 7).all (fun inserted =>
      (parentRouteKeys slice11Parent07 Slice11Routes).contains
        (candidateKey slice11Parent07 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice11Parent07 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice11Parent07_pin07_coverage

theorem slice11Parent07_pin08_coverage :
    (beatInsertionDescriptorsAt 11 slice11Parent07 8).all (fun inserted =>
      (parentRouteKeys slice11Parent07 Slice11Routes).contains
        (candidateKey slice11Parent07 8 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice11Parent07 8 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice11Parent07_pin08_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
