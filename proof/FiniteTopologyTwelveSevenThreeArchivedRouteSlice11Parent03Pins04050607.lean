module

public import FiniteTopologyTwelveSevenThreeArchivedRouteSlice11Parent03
public import FiniteTopologyTwelveSevenThreeArchivedRoutePinVeto

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth

theorem slice11Parent03_pin04_coverage :
    (beatInsertionDescriptorsAt 11 slice11Parent03 4).all (fun inserted =>
      (parentRouteKeys slice11Parent03 Slice11Routes).contains
        (candidateKey slice11Parent03 4 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice11Parent03 4 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice11Parent03_pin04_coverage

theorem slice11Parent03_pin05_coverage :
    (beatInsertionDescriptorsAt 11 slice11Parent03 5).all (fun inserted =>
      (parentRouteKeys slice11Parent03 Slice11Routes).contains
        (candidateKey slice11Parent03 5 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice11Parent03 5 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice11Parent03_pin05_coverage

theorem slice11Parent03_pin06_coverage :
    (beatInsertionDescriptorsAt 11 slice11Parent03 6).all (fun inserted =>
      (parentRouteKeys slice11Parent03 Slice11Routes).contains
        (candidateKey slice11Parent03 6 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice11Parent03 6 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice11Parent03_pin06_coverage

theorem slice11Parent03_pin07_coverage :
    (beatInsertionDescriptorsAt 11 slice11Parent03 7).all (fun inserted =>
      (parentRouteKeys slice11Parent03 Slice11Routes).contains
        (candidateKey slice11Parent03 7 inserted) ||
      !(TwelveDeepSevenFour.markedCandidateCheck 11 slice11Parent03 7 inserted)) = true := by
  apply checkRegrowthPinVeto_sound
  decide +kernel

#print axioms slice11Parent03_pin07_coverage

end FiniteTopology.MarkedOrder.TwelveSevenThreeParentRegrowth
